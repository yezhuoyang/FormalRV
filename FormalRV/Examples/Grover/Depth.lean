/-
  FormalRV.Examples.Grover.Depth — ★★★★★ **`grover_R_depth` IS DISCHARGED.**
  ══════════════════════════════════════════════════════════════════════════════════════════
  ★ LANDED 2026-08-15.  `lake build FormalRV.Examples.Grover.Depth`, EXIT=0.
  ★ RE-LANDED 2026-08-17 on the `Circ.mzInto` readout cell — see "THE READOUT CELL CHANGED" below.

  `grover_R_depth_holds : grover_R_depth` — the SHIPPED field (`Grover.lean:669` → `groverRdepth`,
  `:355`), verbatim and unweakened:

      toffoliDepth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) = 4 * k * (n - 2)
        AND maxLayerWidth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) <= 1

  at every `n >= 2` and every `k, s, anc, rec` — INCLUDING the degenerate layouts `groverW` forbids
  (`groverRdepth` assumes only `2 <= n`, so `anc = rec = 0` is inside its quantifier).
  Axioms: `[propext, Classical.choice, Quot.sound]`.  No `sorry`, no `decide`, no new axiom.

  ⇒ **Grover is 4 of 6**: `W`, `R_count`, `N`, and now `R_depth`.  `S` and `A` remain open.

  ## HOW — AND WHY THIS IS NOT A SECOND DEPTH RAIL

  `Grover.lean:4038`'s `groverRdepthFixed_of_ripple` already reduced the whole obligation to ONE
  hypothesis, `hrip`.  This file proves `hrip` and passes it to that shipped bridge — so the target
  could not be restated even by accident.  The `Layering.Serial` rungs below are declared INTO
  `FormalRV.Shor.Program.Layering.Serial`, extending the canonical serialisation layer
  (`FormalRV/QParam/DepthOne.lean`); nothing here forks it, and no new scheduler, depth function or
  supports walk is defined.  The one genuinely new general rule is `opSupports_reverse` — `Circ.reverse`
  reverses the supports list — under the SAME `cRev` guard `cost_reverse` (`Grover.lean:1607`) uses.
  ⚠ NARROWED 2026-08-20 to `ctrls = []`; the ∀-`ctrls` form became FALSE when a leaf under `n`
  controls started emitting one supports entry per emitted BLOCK instead of one per gate.  `cRev`
  refuses `.ctrl`, so `ctrls` never grows in that induction and the narrowing is free — see the
  theorem's own docstring for the counterexample.

  The proof follows the §13 COST ledger's block decomposition exactly: `andChain`, `mcz` (both
  branches of its compile-time `ite`), the Clifford-only bands, `groverOracle` / `groverDiffusion`,
  and the `k`-loop.  The Toffoli support list is a palindrome — `chain ++ chain.reverse` per `mcz`,
  `4k` blocks — and every consecutive pair shares a wire, which is exactly `Ripple`.

  ## ⚠⚠ WHAT AN ADVERSARIAL AUDIT FOUND, AND WHAT SURVIVED

  The audit re-typed both delivered blocks from the submission text into fresh files, compiled those
  (not the archive), and ran the deletion test mechanically over the transitive constant closure.
  Its verdict was CONFIRMED on unweakened-target, axioms, parametricity and instantiation, and it
  found three things worth carrying:

  1. ⚠⚠ **`hrip` ALONE IS SATISFIED BY A REFUSED WALK, and the submission did not say so.**
     `supportsOf env aenv c = (opSupports env aenv 0 [] [] c).getD []` (`Layering.lean:135`) and
     `Ripple bound p [] = True`, so a `none` walk makes `grover_hrip` trivially true.  It is
     NEUTRALISED twice over — `groverRdepthFixed`'s FIRST conjunct is `exists sups, opSupports … = some sups`
     (the shipped `grover_R_depth_sups`), and the assembly's own `grover_supports_value` proves the
     walk's value — and the audit confirmed computationally that the walk really succeeds
     (`(opSupports … (groverElab 4 1 9 0 0)).isSome = true`; RE-MEASURED under `Circ.mzInto` and
     again under the `(rec + n) + i` record index, still `true`).  ⇒ the COMPOSITE is not vacuous, but
     `grover_hrip` must never be quoted on its own as evidence that the schedule was analysed.
  2. **The `n = 2` and `k = 0` slices are CONTENT-FREE, and that is disclosed by construction.**
     At `n = 2` `mcz`'s compile-time `ite` erases the chain; at `k = 0` the loop has no trips.  In
     both, NO Toffoli survives and `Ripple` follows from the COUNT alone, constraining no schedule.
     They are routed through their own named theorems (`grover_ripple_at_n_two`,
     `grover_ripple_at_k_zero`) rather than folded into the main proof, so the vacuity stays visible.
     **Everything `hrip` actually asserts lives at `n >= 3 AND k >= 1`.**
     ★ `grover_anc_lt_bound` is genuinely FALSE at `k = 0` (audited: at `(3,0,5,100,0)`,
     `wireBound = 6` while `anc+(n-2) = 101`), so `1 <= k` is load-bearing, not decoration.
     ⚠ That `6` was `3` before the record index moved to `(rec + n) + i` — RE-MEASURED, and the
     conclusion is unchanged because `6 << 101`.
  3. ⚠ **PARAMETRICITY, MECHANISED.**  Of 166 local declarations, 86 are reachable from
     `grover_R_depth_holds` and 80 are not — and **every concrete-point fact is unreachable**
     (`andChainSups_6_6`, `mcz_supports_evidence_*`, all `*_measured`, the `f1..f4` controls).
     The target's proof consumes ZERO instantiated facts.  That is the strongest available answer to
     `prove-parametrically-never-instantiate`, and it was measured rather than asserted.
     ⚠ The audit also found four of the assembly lane's OWN lemmas dead (`groverEnv_n`,
     `groverEnv_anc`, `groverEnv_top_n`, `groverEnv_top_k`) while its report claimed a "tight
     surface, no padded ACCEPT count".  They are KEPT (they are honest environment-projection facts
     and deleting history is not the house style) and the overclaim is withdrawn here instead.

  ## ⚠ THE READOUT CELL CHANGED (2026-08-17) — AND *NO* DEPTH CONSTANT MOVED.  RE-MEASURED.

  Grover's readout band is now `Circ.mzInto i r` = `measure i r ⨾ cif r (X i)`, not
  `Circ.mzRecord i r` = `measure i i ⨾ cif i (CX i r ⨾ X i)`; the canonical lowering honours the
  record index, so the `CX` copy is redundant.  (⚠ `r` was `rec + i` when this note was written;
  it is now `(rec + n) + i` — see the next section.)  What that does to THIS file:

  * **THE CELL IS TWO SUPPORT ENTRIES, NOT THREE** — `[(false, [i, r]), (false, [i, r])]` where
    `r` is the record wire, where it was `[[i,i], [i, r, i], [i,i]]` (`mzInto_cell_supports`, §20).
    Measured: the whole walk at `(3,1,3,3,6)` is 29 entries, was 32 — exactly `n = 3` fewer.
  * **NO DEPTH OR WIDTH CONSTANT MOVES, and that is a fact about the METRIC.**  `groverRdepth` is
    `Layering.toffoliDepth` / `maxLayerWidth` — TOFFOLI-layer readings, which see only `true`-tagged
    entries.  Both the deleted `CX` and the two surviving readout entries are `false`-tagged
    Cliffords, so they propagate ready-times and occupy no layer.  Re-measured at all nine
    instantiation points below: every triple is byte-identical to the pre-change measurement.
    ⚠ Do not transplant DJ's `p+6/5 -> p+5/4` here: that is `circDepth` — the ALL-GATE ASAP reading,
    which is NOT blind to the Clifford.  §24.10 explains why Grover has no such number to move.
  * `Circ.wires` of the cell is the same two-element set either way, so the CELL contributes the
    same wires it always did and §24.7's discharge is untouched.  ⚠ The `wireBound` NUMBERS did
    move — see the record-index note below — but only upward, which is the safe direction for
    §24.7 (it proves `anc + (n-2) < wireBound + 1`).

  ## ⚠ THE RECORD INDEX MOVED (2026-08-17b) — `rec + i` -> `(rec + n) + i`.  RE-MEASURED.

  The surface's classical register is PRIVATE and 0-BASED, and `FormalRV/QParamSpec/Parser.lean` resolves a
  PROGRAM's `c[k]` to the physical wire `<program qubits> + k`.  Grover's program width is
  `rec + n`, so its readout cell is now
  `Circ.mzInto (var "i") (((var "rec").add (var "n")).add (var "i"))`.  Three things in this file
  see it, and NOTHING ELSE DOES:

  * `groverProg_kLoop_eq` (§21.1) — the `rfl` drift detector against the parsed program; its
    slot expression is now `((rec + n) + i)`.
  * `grover_supports_value` (§24.6) — its `recordBand_supports` instance is applied at
    `recE := (var "rec").add (var "n")` and its `show` pattern carries the same expression.
    `recordBand_supports` / `mzInto_cell_supports` themselves are PARAMETRIC in `recE` and did
    not need to change.
  * The measured support entries: at `(3,1,3,3,6)` the readout entries are
    `[0,9], [0,9], [1,10], [1,10], [2,11], [2,11]` where they were `[0,6] … [2,8]` — the band
    sits above the data band, as intended.

  ★ **NO DEPTH OR WIDTH CONSTANT MOVED, AND THAT WAS MEASURED, NOT ASSUMED.**  All nine
  instantiation triples below re-measured byte-identical, and the walk length at `(3,1,3,3,6)` is
  still 29 and still `isSome` — the readout entries are `false`-tagged Cliffords and both
  `toffoliDepth` and `maxLayerWidth` read only `true`-tagged entries, so a pure RE-INDEXING of a
  Clifford cannot touch either number.
  ⚠ **`Circ.wireBound` DID move**, because it is wire-sensitive: at `(3,0,5,100,0)` it is now
  `6` (was `3`) against `anc+(n-2) = 101` — so the `1 <= k` hypothesis of `grover_anc_lt_bound`
  is STILL load-bearing — and at `(3,1,3,3,6)` it is now `12` (was `9`) against `anc+(n-2) = 4`.
  `Ripple`'s bound is `wireBound + 1`, and raising it only weakens the wire-range side condition,
  so §24.7 and §24.8 go through unchanged.

  ## INSTANTIATION — evidence, never the claim

  `(n,k,anc,rec) -> (toffoliDepth, 4k(n-2), maxLayerWidth)` at nine points:
  `(4,1,4,8)->(8,8,1)`, `(5,2,5,10)->(24,24,1)`, `(6,1,6,12)->(16,16,1)`, `(4,1,0,0)->(8,8,1)`,
  `(3,1,3,6)->(4,4,1)`, `(7,2,7,14)->(40,40,1)`, `(6,2,0,0)->(32,32,1)`, `(2,3,2,4)->(0,0,0)`,
  `(5,0,5,10)->(0,0,0)`.  The last two are the disclosed content-free slices.
  ★ All nine RE-MEASURED under `Circ.mzInto`; all nine unchanged.
  ★ All nine RE-MEASURED AGAIN under the `(rec + n) + i` record index; all nine STILL unchanged.

  ## VERIFIED BY THE ORCHESTRATOR, NOT TAKEN ON REPORT

  Built here with a deliberately failing sentinel (it errored, so the run was real); `grep` for
  `sorry|sorryAx|native_decide|decide|axiom` over the whole block returns nothing; no shipped name
  (`grover_R_depth`, `groverRdepth`, `groverRdepthFixed`, `groverElab`, `groverEnv`, `Ripple`,
  `supportsOf`) is re-declared here, so nothing is shadowed; and
  `example : grover_R_depth := grover_R_depth_holds` type-checks, which is what proves the delivered
  result IS the shipped Prop.
-/
import FormalRV.Examples.Grover.GadgetSpec
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisCostAlgebra

/-! ═══════════════════════════════════════════════════════════════════════════════════════════
    SCRATCH — ASSEMBLY LANE.  PART 0 = the four block lanes' `Layering.Serial` rungs, merged and
    DEDUPED.  PART 1 = their `FormalRV.Examples.Grover.Spec` blocks.  PART 2 = MY assembly.
    ═══════════════════════════════════════════════════════════════════════════════════════════ -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Shor.Program.Layering.Serial

open FormalRV.Shor.Program.Layering
open FormalRV.Shor.Program.GateLang

/-! ## §H. F1 — `opSupports` on a loop, equationally.  (FOUNDATION LANE) -/

theorem foldl_append_acc {α : Type} (L : Nat → List α) :
    ∀ (l : List Nat) (acc : List α),
      l.foldl (fun a k => a ++ L k) acc = acc ++ l.foldl (fun a k => a ++ L k) [] := by
  intro l
  induction l with
  | nil => intro acc; exact (List.append_nil acc).symm
  | cons k r ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih (acc ++ L k), ih (List.nil ++ L k),
        List.nil_append, List.append_assoc]

theorem opSupports_fold_some (F : Nat → Option (List (Bool × List Nat)))
    (L : Nat → List (Bool × List Nat)) :
    ∀ (l : List Nat), (∀ k ∈ l, F k = some (L k)) → ∀ (acc : List (Bool × List Nat)),
      (l.foldl (fun a k => match a, F k with
          | some x, some y => some (x ++ y) | _, _ => none) (some acc))
        = some (l.foldl (fun a k => a ++ L k) acc) := by
  intro l
  induction l with
  | nil => intro _ acc; rfl
  | cons k r ih =>
      intro hall acc
      have hk : F k = some (L k) := hall k (List.mem_cons_self ..)
      rw [List.foldl_cons, List.foldl_cons]
      show (r.foldl _ (match some acc, F k with
              | some x, some y => some (x ++ y) | _, _ => none)) = _
      rw [hk]
      exact ih (fun j hj => hall j (List.mem_cons_of_mem _ hj)) (acc ++ L k)

theorem opSupports_foldl_seq (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (g : Nat → Circ) (L : Nat → List (Bool × List Nat)) :
    ∀ (l : List Nat), (∀ k ∈ l, opSupports env aenv off ctrls deps (g k) = some (L k)) →
      ∀ (seed : Circ) (X : List (Bool × List Nat)),
        opSupports env aenv off ctrls deps seed = some X →
        opSupports env aenv off ctrls deps (l.foldl (fun acc k => acc ⨾ g k) seed)
          = some (l.foldl (fun a k => a ++ L k) X) := by
  intro l
  induction l with
  | nil => intro _ seed X hX; exact hX
  | cons k r ih =>
      intro hall seed X hX
      rw [List.foldl_cons, List.foldl_cons]
      exact ih (fun j hj => hall j (List.mem_cons_of_mem _ hj)) (seed ⨾ g k) (X ++ L k)
        (opSupports_seq_eq env aenv off ctrls deps seed (g k) X (L k) hX
          (hall k (List.mem_cons_self ..)))

theorem opSupports_unrollAsc (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (g : Nat → Circ) (L : Nat → List (Bool × List Nat)) (m : Nat)
    (h : ∀ k, k < m → opSupports env aenv off ctrls deps (g k) = some (L k)) :
    opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m)
      = some ((List.range m).foldl (fun a k => a ++ L k) []) :=
  opSupports_foldl_seq env aenv off ctrls deps g L (List.range m)
    (fun k hk => h k (List.mem_range.mp hk)) Circ.skip [] rfl

theorem opSupports_forRange_eq (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (L : Nat → List (Bool × List Nat))
    (h : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
      opSupports ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps b = some (L k)) :
    opSupports env aenv off ctrls deps (Circ.forRange v lo hi b)
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => a ++ L k) []) :=
  opSupports_fold_some
    (fun k => opSupports ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps b) L
    (List.range (hi.eval env aenv - lo.eval env aenv))
    (fun k hk => h k (List.mem_range.mp hk)) []

private def f1Good (_ : Nat) : Circ := Circ.X (.lit 0)
private def f1Bad (k : Nat) : Circ := if k = 1 then Circ.prim "bad" [] else Circ.X (.lit 0)

theorem f1_positive_control :
    opSupports [] [] 0 [] [] (FormalRV.QParam.unrollAsc f1Good 3)
      = some [(false, [0]), (false, [0]), (false, [0])] := rfl

theorem f1_negative_control :
    opSupports [] [] 0 [] [] (FormalRV.QParam.unrollAsc f1Bad 3) = none := rfl

/-! ## §I. F2 — `Ripple` under the loop fold.  (FOUNDATION LANE) -/

theorem Ripple_of_all_cliff (bound : Nat) : ∀ (L : List (Bool × List Nat)),
    (∀ op ∈ L, op.1 = false) → ∀ (p : Option (List Nat)), Ripple bound p L := by
  intro L
  induction L with
  | nil => intro _ p; trivial
  | cons a t ih =>
      intro hall p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih (fun op hop => hall op (List.mem_cons_of_mem _ hop)) p
      · exact absurd (hall (true, s) (List.mem_cons_self ..)) (by simp)

/-- ★ NEW (BANDS LANE): the `lastTagged` mirror of `Ripple_of_all_cliff`. -/
theorem lastTagged_of_all_cliff : ∀ (L : List (Bool × List Nat)),
    (∀ op ∈ L, op.1 = false) → ∀ (p : Option (List Nat)), lastTagged p L = p := by
  intro L
  induction L with
  | nil => intro _ p; rfl
  | cons a t ih =>
      intro hall p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih (fun op hop => hall op (List.mem_cons_of_mem _ hop)) p
      · exact absurd (hall (true, s) (List.mem_cons_self ..)) (by simp)

theorem Ripple_foldl_range (bound : Nat) (L : Nat → List (Bool × List Nat))
    (P : Nat → Option (List Nat) → Prop) (p : Option (List Nat)) (acc : List (Bool × List Nat))
    (hacc : Ripple bound p acc) (h0 : P 0 (lastTagged p acc)) :
    ∀ (m : Nat),
      (∀ k, k < m → ∀ q, P k q → Ripple bound q (L k) ∧ P (k + 1) (lastTagged q (L k))) →
      Ripple bound p ((List.range m).foldl (fun a k => a ++ L k) acc)
        ∧ P m (lastTagged p ((List.range m).foldl (fun a k => a ++ L k) acc)) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hacc, h0⟩
  | succ j ih =>
      intro hstep
      obtain ⟨hr, hp⟩ := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
      have hrange : (List.range (j + 1)).foldl (fun a k => a ++ L k) acc
          = ((List.range j).foldl (fun a k => a ++ L k) acc) ++ L j := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hcell, hnext⟩ := hstep j (Nat.lt_succ_self j) _ hp
      rw [hrange, lastTagged_append]
      exact ⟨(Ripple_append bound _ _ p).mpr ⟨hr, hcell⟩, hnext⟩

theorem Ripple_unrollAsc (bound : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ctrls deps : List Nat) (g : Nat → Circ) (L : Nat → List (Bool × List Nat))
    (P : Nat → Option (List Nat) → Prop) (m : Nat) (p : Option (List Nat))
    (hsome : ∀ k, k < m → opSupports env aenv off ctrls deps (g k) = some (L k))
    (hstep : ∀ k, k < m → ∀ q, P k q → Ripple bound q (L k) ∧ P (k + 1) (lastTagged q (L k)))
    (h0 : P 0 p) :
    opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m)
        = some ((List.range m).foldl (fun a k => a ++ L k) [])
      ∧ Ripple bound p ((List.range m).foldl (fun a k => a ++ L k) [])
      ∧ P m (lastTagged p ((List.range m).foldl (fun a k => a ++ L k) [])) := by
  have h := Ripple_foldl_range bound L P p [] (Ripple_nil bound p) h0 m hstep
  exact ⟨opSupports_unrollAsc env aenv off ctrls deps g L m hsome, h.1, h.2⟩

private def f2Bad : Nat → List (Bool × List Nat)
  | 0 => [(true, [0, 1, 2])]
  | _ => [(true, [3, 4, 5])]

theorem f2_negative_control :
    Ripple 10 none (f2Bad 0) ∧ Ripple 10 none (f2Bad 1)
      ∧ ¬ Ripple 10 none ((List.range 2).foldl (fun a k => a ++ f2Bad k) []) := by
  refine ⟨⟨fun l hl => absurd hl (by simp), trivial⟩,
          ⟨fun l hl => absurd hl (by simp), trivial⟩, ?_⟩
  intro h
  have hfold : (List.range 2).foldl (fun a k => a ++ f2Bad k) []
      = [(true, [0, 1, 2]), (true, [3, 4, 5])] := rfl
  rw [hfold] at h
  obtain ⟨w, hw1, hw2, -⟩ := h.2.1 [0, 1, 2] rfl
  simp at hw1 hw2
  omega

/-! ## §J. F3 — `Ripple` under reversal.  (FOUNDATION LANE) -/

def firstTagged : List (Bool × List Nat) → Option (List Nat)
  | []              => none
  | (true,  s) :: _ => some s
  | (false, _) :: r => firstTagged r

theorem firstTagged_nil : firstTagged [] = none := rfl

theorem firstTagged_true (s : List Nat) (r : List (Bool × List Nat)) :
    firstTagged ((true, s) :: r) = some s := rfl

theorem firstTagged_false (s : List Nat) (r : List (Bool × List Nat)) :
    firstTagged ((false, s) :: r) = firstTagged r := rfl

theorem lastTagged_split : ∀ (L : List (Bool × List Nat)) (p : Option (List Nat)),
    (lastTagged none L = none ∧ lastTagged p L = p)
      ∨ (∃ s, lastTagged none L = some s ∧ lastTagged p L = some s) := by
  intro L
  induction L with
  | nil => intro p; exact Or.inl ⟨rfl, rfl⟩
  | cons a t ih =>
      intro p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih p
      · rcases ih (some s) with ⟨h1, h2⟩ | ⟨s', h1, h2⟩
        · exact Or.inr ⟨s, h2, h2⟩
        · exact Or.inr ⟨s', h2, h2⟩

theorem lastTagged_none_some (L : List (Bool × List Nat)) (p : Option (List Nat)) (l : List Nat)
    (h : lastTagged none L = some l) : lastTagged p L = some l := by
  rcases lastTagged_split L p with ⟨h1, -⟩ | ⟨s, h1, h2⟩
  · exact absurd (h1.symm.trans h) (by simp)
  · rw [h2, ← Option.some_inj.mp (h1.symm.trans h)]

theorem lastTagged_of_firstTagged_none : ∀ (L : List (Bool × List Nat)),
    firstTagged L = none → ∀ (p : Option (List Nat)), lastTagged p L = p := by
  intro L
  induction L with
  | nil => intro _ p; rfl
  | cons a t ih =>
      intro h p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih h p
      · exact absurd h (by simp [firstTagged])

theorem lastTagged_none_reverse : ∀ (L : List (Bool × List Nat)),
    lastTagged none L.reverse = firstTagged L := by
  intro L
  induction L with
  | nil => rfl
  | cons a t ih =>
      obtain ⟨b, s⟩ := a
      rw [List.reverse_cons, lastTagged_append]
      cases b
      · rw [ih]; rfl
      · rfl

theorem Ripple_firstTagged (bound : Nat) : ∀ (L : List (Bool × List Nat))
    (p : Option (List Nat)), Ripple bound p L → ∀ (l : List Nat), p = some l →
      ∀ (f : List Nat), firstTagged L = some f → ∃ w, w ∈ l ∧ w ∈ f ∧ w < bound := by
  intro L
  induction L with
  | nil => intro _ _ _ _ f hf; exact absurd hf (by simp [firstTagged])
  | cons a t ih =>
      intro p hrip l hp f hf
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih p hrip l hp f hf
      · obtain rfl : s = f := Option.some_inj.mp hf
        exact hrip.1 l hp

theorem Ripple_reverse_gen (bound : Nat) : ∀ (L : List (Bool × List Nat))
    (p q : Option (List Nat)), Ripple bound p L →
      (∀ l, lastTagged none L = some l → ∀ l', q = some l' → ∃ w, w ∈ l' ∧ w ∈ l ∧ w < bound) →
      Ripple bound q L.reverse := by
  intro L
  induction L with
  | nil => intro _ q _ _; exact Ripple_nil bound q
  | cons a t ih =>
      intro p q hrip hturn
      obtain ⟨b, s⟩ := a
      rw [List.reverse_cons]
      cases b
      · refine (Ripple_append bound _ _ q).mpr ⟨ih p q hrip hturn, ?_⟩
        exact trivial
      · obtain ⟨hsh, hrest⟩ := hrip
        refine (Ripple_append bound _ _ q).mpr ⟨?_, ?_⟩
        · refine ih (some s) q hrest ?_
          intro l hl l' hq
          exact hturn l (lastTagged_none_some t (some s) l hl) l' hq
        · refine ⟨?_, trivial⟩
          intro l hl
          rcases lastTagged_split t.reverse q with ⟨h1, h2⟩ | ⟨s', h1, h2⟩
          · have hft : firstTagged t = none := by rw [← lastTagged_none_reverse]; exact h1
            have hq : q = some l := by rw [← h2]; exact hl
            have hlast : lastTagged (some s) t = some s :=
              lastTagged_of_firstTagged_none t hft (some s)
            exact hturn s hlast l hq
          · have hls : l = s' := (Option.some_inj.mp (h2.symm.trans hl)).symm
            have hft : firstTagged t = some s' := by rw [← lastTagged_none_reverse]; exact h1
            obtain ⟨w, hw1, hw2, hw3⟩ := Ripple_firstTagged bound t (some s) hrest s rfl s' hft
            exact ⟨w, by rw [hls]; exact hw2, hw1, hw3⟩

theorem Ripple_reverse (bound : Nat) (L : List (Bool × List Nat)) (h : Ripple bound none L) :
    Ripple bound none L.reverse :=
  Ripple_reverse_gen bound L none none h (fun _ _ _ hq => absurd hq (by simp))

private def f3Blk : List (Bool × List Nat) := [(true, [5, 0]), (true, [0, 1])]

theorem f3_negative_control :
    Ripple 10 (some [5]) f3Blk ∧ ¬ Ripple 10 (some [5]) f3Blk.reverse := by
  refine ⟨⟨fun l hl => ⟨5, ?_, by simp, by omega⟩, ⟨fun l hl => ⟨0, ?_, by simp, by omega⟩,
      trivial⟩⟩, ?_⟩
  · obtain rfl : [5] = l := Option.some_inj.mp hl; simp
  · obtain rfl : [5, 0] = l := Option.some_inj.mp hl; simp
  · intro h
    have hrev : f3Blk.reverse = [(true, [0, 1]), (true, [5, 0])] := rfl
    rw [hrev] at h
    obtain ⟨w, hw1, hw2, -⟩ := h.1 [5] rfl
    simp at hw1 hw2
    omega

/-! ## §K. F4 — the two convenience rules.  (FOUNDATION LANE) -/

theorem Ripple_of_common_wire_none (bound w : Nat) (hwb : w < bound)
    (sups : List (Bool × List Nat)) (h : ∀ op ∈ sups, op.1 = true → w ∈ op.2) :
    Ripple bound none sups :=
  Ripple_of_common_wire bound w hwb sups none h (fun _ hl => absurd hl (by simp))

theorem Ripple_append_reverse (bound : Nat) (L : List (Bool × List Nat)) (p : Option (List Nat))
    (hL : Ripple bound p L)
    (hturn : ∀ l, lastTagged none L = some l → ∃ w, w ∈ l ∧ w < bound) :
    Ripple bound p (L ++ L.reverse) := by
  refine (Ripple_append bound L L.reverse p).mpr ⟨hL, ?_⟩
  refine Ripple_reverse_gen bound L p (lastTagged p L) hL ?_
  intro l hl l' hpl
  obtain ⟨w, hw, hwb⟩ := hturn l hl
  have hll : l = l' := Option.some_inj.mp ((lastTagged_none_some L p l hl).symm.trans hpl)
  exact ⟨w, by rw [← hll]; exact hw, hw, hwb⟩

theorem lastTagged_append_reverse (L : List (Bool × List Nat)) (p : Option (List Nat))
    (s : List Nat) (hs : firstTagged L = some s) :
    lastTagged p (L ++ L.reverse) = some s := by
  rw [lastTagged_append]
  exact lastTagged_none_some L.reverse _ s (by rw [lastTagged_none_reverse]; exact hs)

private def f4Out : List (Bool × List Nat) := [(true, [5])]

theorem f4_negative_control_turn :
    Ripple 2 none f4Out ∧ ¬ Ripple 2 none (f4Out ++ f4Out.reverse) := by
  refine ⟨⟨fun l hl => absurd hl (by simp), trivial⟩, ?_⟩
  intro h
  have hcat : f4Out ++ f4Out.reverse = [(true, [5]), (true, [5])] := rfl
  rw [hcat] at h
  obtain ⟨w, hw1, -, hw3⟩ := h.2.1 [5] rfl
  simp at hw1
  omega

private def f4Cw : List (Bool × List Nat) := [(true, [0, 1, 2]), (false, [9]), (true, [2, 3, 4])]
private def f4CwBad : List (Bool × List Nat) := [(true, [0, 1, 2]), (false, [9]), (true, [3, 4, 5])]

theorem f4_negative_control_common :
    Ripple 10 none f4Cw ∧ ¬ Ripple 10 none f4CwBad
      ∧ layerWidthsOf 10 f4Cw = [1, 1] ∧ layerWidthsOf 10 f4CwBad = [2] := by
  have hcw : ∀ op ∈ f4Cw, op.1 = true → 2 ∈ op.2 := by
    intro op hop h1
    simp only [f4Cw, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl
    · simp
    · exact absurd h1 (by simp)
    · simp
  have hrip : Ripple 10 none f4Cw := Ripple_of_common_wire_none 10 2 (by omega) f4Cw hcw
  refine ⟨hrip, ?_, ?_, rfl⟩
  · intro h
    obtain ⟨w, hw1, hw2, -⟩ := h.2.1 [0, 1, 2] rfl
    simp at hw1 hw2
    omega
  · have h := layerWidthsOf_ripple 10 f4Cw hrip
    rw [h]
    rfl

/-! ## §M1.  The `List.range`-`map` companion.  (ANDCHAIN LANE) -/

theorem foldl_append_singleton {α : Type} (e : Nat → α) :
    ∀ (l : List Nat) (acc : List α), l.foldl (fun a k => a ++ [e k]) acc = acc ++ l.map e := by
  intro l
  induction l with
  | nil => intro acc; exact (List.append_nil acc).symm
  | cons k r ih =>
      intro acc
      rw [List.foldl_cons, ih (acc ++ [e k]), List.map_cons, List.append_assoc]
      rfl

theorem Ripple_map_range_chain (bound : Nat) :
    ∀ (m : Nat) (S : Nat → List Nat) (w : Nat → Nat),
      (∀ k, k + 1 < m → w k ∈ S k ∧ w k ∈ S (k + 1) ∧ w k < bound) →
      ∀ (p : Option (List Nat)),
        (0 < m → ∀ l, p = some l → ∃ v, v ∈ l ∧ v ∈ S 0 ∧ v < bound) →
        Ripple bound p ((List.range m).map (fun k => ((true : Bool), S k))) := by
  intro m
  induction m with
  | zero => intro S w _ p _; exact Ripple_nil bound p
  | succ j ih =>
      intro S w hsh p hp
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine ⟨hp (Nat.succ_pos j), ?_⟩
      refine ih (fun k => S (k + 1)) (fun k => w (k + 1)) (fun k hk => hsh (k + 1) (by omega))
        (some (S 0)) ?_
      intro hj l hl
      obtain rfl : S 0 = l := Option.some_inj.mp hl
      obtain ⟨h1, h2, h3⟩ := hsh 0 (by omega)
      exact ⟨w 0, h1, h2, h3⟩

theorem lastTagged_map_range_true_zero (S : Nat → List Nat) (p : Option (List Nat)) :
    lastTagged p ((List.range 0).map (fun k => ((true : Bool), S k))) = p := rfl

theorem lastTagged_map_range_true_succ (S : Nat → List Nat) (j : Nat) (p : Option (List Nat)) :
    lastTagged p ((List.range (j + 1)).map (fun k => ((true : Bool), S k))) = some (S j) := by
  rw [List.range_succ, List.map_append, lastTagged_append]
  rfl

theorem opSupports_unrollAsc_map (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (g : Nat → Circ) (e : Nat → Bool × List Nat) (m : Nat)
    (h : ∀ k, k < m → opSupports env aenv off ctrls deps (g k) = some [e k]) :
    opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m)
      = some ((List.range m).map e) := by
  rw [opSupports_unrollAsc env aenv off ctrls deps g (fun k => [e k]) m h]
  exact congrArg some ((foldl_append_singleton e (List.range m) []).trans (List.nil_append _))

/-! ## §M2.  The compute / kick / uncompute block.  (MCZ LANE) -/

theorem firstTagged_append : ∀ (x y : List (Bool × List Nat)),
    firstTagged (x ++ y) = Option.or (firstTagged x) (firstTagged y) := by
  intro x
  induction x with
  | nil => intro y; rfl
  | cons a t ih =>
      intro y
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih y
      · rfl

theorem Ripple_of_firstTagged_none : ∀ (bound : Nat) (L : List (Bool × List Nat)),
    firstTagged L = none → ∀ (p : Option (List Nat)), Ripple bound p L := by
  intro bound L
  induction L with
  | nil => intro _ p; trivial
  | cons a t ih =>
      intro h p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih h p
      · exact absurd h (by simp [firstTagged])

/-- ★★ `Ripple`'s dependence on the incoming frontier is ENTIRELY through `firstTagged`.
    ⚠ DEDUP: the kLoop lane delivered this same rule under the name `Ripple_relax_front`; one
    copy is kept and every consumer routed through it. -/
theorem Ripple_refront (bound : Nat) : ∀ (L : List (Bool × List Nat)) (p q : Option (List Nat)),
    Ripple bound p L →
    (∀ e, firstTagged L = some e → ∀ l, q = some l → ∃ w, w ∈ l ∧ w ∈ e ∧ w < bound) →
    Ripple bound q L := by
  intro L
  induction L with
  | nil => intro _ _ _ _; trivial
  | cons a t ih =>
      intro p q hrip hq
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih p q hrip hq
      · exact ⟨fun l hl => hq s rfl l hl, hrip.2⟩

theorem Ripple_palindrome_mid (bound : Nat) (A M : List (Bool × List Nat))
    (p : Option (List Nat)) (hM : firstTagged M = none) (hA : Ripple bound p A)
    (hturn : ∀ l, lastTagged none A = some l → ∃ w, w ∈ l ∧ w < bound) :
    Ripple bound p (A ++ (M ++ A.reverse)) := by
  refine (Ripple_append bound A (M ++ A.reverse) p).mpr ⟨hA, ?_⟩
  refine (Ripple_append bound M A.reverse (lastTagged p A)).mpr
    ⟨Ripple_of_firstTagged_none bound M hM _, ?_⟩
  rw [lastTagged_of_firstTagged_none M hM (lastTagged p A)]
  refine Ripple_reverse_gen bound A p (lastTagged p A) hA ?_
  intro l hl l' hpl
  obtain ⟨w, hw, hwb⟩ := hturn l hl
  have hll : l = l' := Option.some_inj.mp ((lastTagged_none_some A p l hl).symm.trans hpl)
  exact ⟨w, by rw [← hll]; exact hw, hw, hwb⟩

theorem lastTagged_palindrome_mid (A M : List (Bool × List Nat)) (p : Option (List Nat))
    (hM : firstTagged M = none) :
    lastTagged p (A ++ (M ++ A.reverse)) = Option.or (firstTagged A) p := by
  rw [lastTagged_append, lastTagged_append, lastTagged_of_firstTagged_none M hM]
  cases hf : firstTagged A with
  | some s =>
      show lastTagged (lastTagged p A) A.reverse = some s
      exact lastTagged_none_some A.reverse _ s (by rw [lastTagged_none_reverse]; exact hf)
  | none =>
      show lastTagged (lastTagged p A) A.reverse = p
      have hrn : firstTagged A.reverse = none := by
        have := lastTagged_none_reverse A.reverse
        rw [List.reverse_reverse] at this
        rw [← this]
        exact lastTagged_of_firstTagged_none A hf none
      rw [lastTagged_of_firstTagged_none A.reverse hrn, lastTagged_of_firstTagged_none A hf]

/-! ## §M3.  The repeated-block / loop rule.  (KLOOP LANE) -/

theorem Ripple_of_countP_zero (bound : Nat) : ∀ (L : List (Bool × List Nat)),
    L.countP (fun op => op.1) = 0 → ∀ (p : Option (List Nat)), Ripple bound p L := by
  intro L
  induction L with
  | nil => intro _ p; trivial
  | cons a t ih =>
      intro h p
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih (by simpa [List.countP_cons] using h) p
      · rw [List.countP_cons] at h; simp at h

theorem lastTagged_idem (B : List (Bool × List Nat)) :
    lastTagged (lastTagged none B) B = lastTagged none B := by
  rcases lastTagged_split B (lastTagged none B) with ⟨_, h2⟩ | ⟨s, h1, h2⟩
  · rw [h2]
  · rw [h2, h1]

theorem lastTagged_repeat (B : List (Bool × List Nat)) : ∀ m : Nat,
    lastTagged none ((List.range m).foldl (fun a _ => a ++ B) [])
      = (if m = 0 then none else lastTagged none B) := by
  intro m
  induction m with
  | zero => rfl
  | succ j ih =>
      have hrange : (List.range (j + 1)).foldl (fun a _ => a ++ B) []
          = ((List.range j).foldl (fun a _ => a ++ B) []) ++ B := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hrange, lastTagged_append, ih]
      by_cases hj : j = 0
      · subst hj; simp
      · rw [if_neg hj, if_neg (Nat.succ_ne_zero j)]
        exact lastTagged_idem B

theorem Ripple_repeat_gen (bound : Nat) (B : List (Bool × List Nat))
    (hB : ∀ q, (q = none ∨ q = lastTagged none B) → Ripple bound q B) :
    ∀ m : Nat, Ripple bound none ((List.range m).foldl (fun a _ => a ++ B) []) := by
  intro m
  refine (Ripple_foldl_range bound (fun _ => B) (fun _ q => q = none ∨ q = lastTagged none B)
    none [] (Ripple_nil bound none) (Or.inl rfl) m ?_).1
  intro k _ q hq
  refine ⟨hB q hq, ?_⟩
  rcases lastTagged_split B q with ⟨h1, h2⟩ | ⟨s, h1, h2⟩
  · rcases hq with rfl | rfl
    · exact Or.inl h2
    · exact Or.inl (h2.trans h1)
  · exact Or.inr (h2.trans h1.symm)

theorem Ripple_repeat (bound : Nat) (B : List (Bool × List Nat))
    (hrip : Ripple bound none B)
    (hseam : ∀ e, lastTagged none B = some e → ∀ fr, firstTagged B = some fr →
      ∃ w, w ∈ e ∧ w ∈ fr ∧ w < bound) :
    ∀ m : Nat, Ripple bound none ((List.range m).foldl (fun a _ => a ++ B) []) := by
  refine Ripple_repeat_gen bound B ?_
  intro q hq
  refine Ripple_refront bound B none q hrip ?_
  intro fr hfr l hl
  rcases hq with rfl | rfl
  · exact absurd hl (by simp)
  · exact hseam l hl fr hfr

theorem Ripple_repeat_block_derived (bound : Nat) (B : List (Bool × List Nat)) (s0 : List Nat)
    (hB : ∀ q, (q = none ∨ q = some s0) → Ripple bound q B ∧ lastTagged q B = some s0) (m : Nat) :
    Ripple bound none ((List.range m).foldl (fun a _ => a ++ B) []) := by
  have h0 : lastTagged none B = some s0 := (hB none (Or.inl rfl)).2
  refine Ripple_repeat_gen bound B (fun q hq => (hB q ?_).1) m
  rcases hq with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr h0

theorem seam_of_same_cell (bound : Nat) (B : List (Bool × List Nat))
    (hfl : firstTagged B = lastTagged none B)
    (hin : ∀ fr, firstTagged B = some fr → ∃ w, w ∈ fr ∧ w < bound) :
    ∀ e, lastTagged none B = some e → ∀ fr, firstTagged B = some fr →
      ∃ w, w ∈ e ∧ w ∈ fr ∧ w < bound := by
  intro e he fr hfr
  obtain ⟨w, hw, hwb⟩ := hin fr hfr
  have hfe : some fr = some e := by rw [← hfr, hfl, he]
  obtain rfl : fr = e := Option.some_inj.mp hfe
  exact ⟨w, hw, hw, hwb⟩

theorem Ripple_repeat_same_cell (bound : Nat) (B : List (Bool × List Nat))
    (hrip : Ripple bound none B)
    (hfl : firstTagged B = lastTagged none B)
    (hin : ∀ fr, firstTagged B = some fr → ∃ w, w ∈ fr ∧ w < bound) :
    ∀ m : Nat, Ripple bound none ((List.range m).foldl (fun a _ => a ++ B) []) :=
  Ripple_repeat bound B hrip (seam_of_same_cell bound B hfl hin)

theorem Ripple_unrollAsc_repeat (bound : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ctrls deps : List Nat) (g : Nat → Circ) (B : List (Bool × List Nat)) (m : Nat)
    (hcell : ∀ j, j < m → opSupports env aenv off ctrls deps (g j) = some B)
    (hrip : Ripple bound none B)
    (hseam : ∀ e, lastTagged none B = some e → ∀ fr, firstTagged B = some fr →
      ∃ w, w ∈ e ∧ w ∈ fr ∧ w < bound) :
    opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m)
        = some ((List.range m).foldl (fun a _ => a ++ B) [])
      ∧ Ripple bound none ((List.range m).foldl (fun a _ => a ++ B) [])
      ∧ lastTagged none ((List.range m).foldl (fun a _ => a ++ B) [])
        = (if m = 0 then none else lastTagged none B) :=
  ⟨opSupports_unrollAsc env aenv off ctrls deps g (fun _ => B) m hcell,
   Ripple_repeat bound B hrip hseam m, lastTagged_repeat B m⟩

theorem opSupports_unrollAsc_zero (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ctrls deps : List Nat) (g : Nat → Circ) :
    opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g 0) = some [] := rfl

private def mBlk : List (Bool × List Nat) :=
  [(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9]),
   (false, [5,9]),
   (true, [4,8,9]), (true, [3,7,8]), (true, [2,6,7]), (true, [0,1,6])]

private def mBlkNoUncompute : List (Bool × List Nat) :=
  [(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9]), (false, [5,9])]

theorem m_block_ripples : Ripple 12 none mBlk := by
  refine ⟨by simp, ?_⟩
  refine ⟨fun l hl => ⟨6, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨7, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨8, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨8, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨8, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨7, by cases hl; simp, by simp, by omega⟩, ?_⟩
  exact ⟨fun l hl => ⟨6, by cases hl; simp, by simp, by omega⟩, trivial⟩

theorem m_blockNo_ripples : Ripple 12 none mBlkNoUncompute := by
  refine ⟨by simp, ?_⟩
  refine ⟨fun l hl => ⟨6, by cases hl; simp, by simp, by omega⟩, ?_⟩
  refine ⟨fun l hl => ⟨7, by cases hl; simp, by simp, by omega⟩, ?_⟩
  exact ⟨fun l hl => ⟨8, by cases hl; simp, by simp, by omega⟩, trivial⟩

theorem m_repeat_positive_control :
    Ripple 12 none ((List.range 2).foldl (fun a _ => a ++ mBlk) [])
      ∧ layerWidthsOf 12 ((List.range 2).foldl (fun a _ => a ++ mBlk) []) = List.replicate 16 1 := by
  have h := Ripple_repeat_same_cell 12 mBlk m_block_ripples rfl
    (fun fr hfr => ⟨0, by cases hfr; simp, by omega⟩) 2
  refine ⟨h, ?_⟩
  have hc : ((List.range 2).foldl (fun a _ => a ++ mBlk) []).countP (fun op => op.1) = 16 := rfl
  rw [layerWidthsOf_ripple 12 _ h, hc]

set_option maxRecDepth 8000 in
theorem m_repeat_negative_control :
    layerWidthsOf 12 mBlkNoUncompute = List.replicate 4 1
      ∧ ¬ Ripple 12 none ((List.range 2).foldl (fun a _ => a ++ mBlkNoUncompute) [])
      ∧ layerWidthsOf 12 ((List.range 2).foldl (fun a _ => a ++ mBlkNoUncompute) [])
          = [1, 1, 2, 2, 1, 1] := by
  have hc4 : mBlkNoUncompute.countP (fun op => op.1) = 4 := rfl
  refine ⟨by rw [layerWidthsOf_ripple 12 _ m_blockNo_ripples, hc4], ?_, rfl⟩
  intro h
  have hcat : (List.range 2).foldl (fun a _ => a ++ mBlkNoUncompute) []
      = [(true,[0,1,6]), (true,[2,6,7]), (true,[3,7,8]), (true,[4,8,9]), (false,[5,9]),
         (true,[0,1,6]), (true,[2,6,7]), (true,[3,7,8]), (true,[4,8,9]), (false,[5,9])] := rfl
  rw [hcat] at h
  obtain ⟨w, hw1, hw2, -⟩ := h.2.2.2.2.1 [4, 8, 9] rfl
  simp at hw1 hw2
  omega

private def mOut : List (Bool × List Nat) := [(true, [5])]

theorem m_range_negative_control :
    firstTagged mOut = lastTagged none mOut ∧ Ripple 2 none mOut
      ∧ ¬ Ripple 2 none ((List.range 2).foldl (fun a _ => a ++ mOut) []) := by
  refine ⟨rfl, ⟨fun l hl => absurd hl (by simp), trivial⟩, ?_⟩
  intro h
  have hcat : (List.range 2).foldl (fun a _ => a ++ mOut) []
      = [(true, [5]), (true, [5])] := rfl
  rw [hcat] at h
  obtain ⟨w, hw1, -, hw3⟩ := h.2.1 [5] rfl
  simp at hw1
  omega

/-! ## §M4.  ★ NEW (ASSEMBLY LANE) — MEMBERSHIP THROUGH THE LOOP FOLD.

The wire-range side conditions of every block rule are discharged, at the top of the assembly,
from ONE fact: every wire occurring in an entry of the whole program's supports list is a wire of
the program (`opSupports_mem_wires`, §24).  To USE that fact on a wire buried inside the `k`-loop
we need the entry carrying it to be a MEMBER of the whole list — hence these two rungs. -/

/-- The accumulator survives an appending fold. -/
theorem mem_foldl_append_acc {α : Type} (L : Nat → List α) (x : α) :
    ∀ (l : List Nat) (acc : List α), x ∈ acc → x ∈ l.foldl (fun a k => a ++ L k) acc := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons k r ih =>
      intro acc h
      rw [List.foldl_cons]
      exact ih (acc ++ L k) (List.mem_append_left _ h)

/-- An entry of any cell of an appending fold is an entry of the fold. -/
theorem mem_foldl_append_of_mem {α : Type} (L : Nat → List α) (x : α) :
    ∀ (l : List Nat) (acc : List α) (j : Nat), j ∈ l → x ∈ L j →
      x ∈ l.foldl (fun a k => a ++ L k) acc := by
  intro l
  induction l with
  | nil => intro _ _ hj; exact absurd hj (by simp)
  | cons k r ih =>
      intro acc j hj hx
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hj with rfl | h
      · exact mem_foldl_append_acc L x r (acc ++ L j) (List.mem_append_right acc hx)
      · exact ih (acc ++ L k) j h hx

end FormalRV.Shor.Program.Layering.Serial

/-! ═══════════════════════════════════════════════════════════════════════════════════════════
    PART 1 — the four block lanes' `FormalRV.Examples.Grover.Spec` blocks.
    ═══════════════════════════════════════════════════════════════════════════════════════════ -/

namespace FormalRV.Examples.Grover.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.Layering
open FormalRV.Shor.Program.Layering.Serial

set_option maxRecDepth 40000

/-! ## §13.2′  ★★ `Circ.reverse` REVERSES THE SUPPORTS LIST.  (FOUNDATION LANE, bonus rung) -/

/-- ⚠⚠ **NARROWED 2026-08-20 — `ctrls` IS NOW PINNED TO `[]`, AND THE ∀-`ctrls` FORM IS FALSE.**

    The statement used to quantify over an arbitrary accumulated control list.  That was sound only
    because every leaf emitted a ONE-ELEMENT supports list at every control depth (past `Gate`'s
    three-gate ceiling the walk returned `none`, and `none = none.map reverse` by `rfl`).  Since
    the 2026-08-20 cost/layering widening a leaf under `n` controls emits one entry PER EMITTED
    BLOCK — `blockSupports s (ctrlBlocks …)`, which is `replicate x (true, s) ++ replicate r
    (false, s)` — and that list is not equal to its own reverse whenever `r > 0` and `x > 0`.

    ★ CONCRETE COUNTEREXAMPLE to the old statement: `c = Circ.CCX a b d`, `ctrls = [w]`.
    `c.reverse = c`, so the left side is `blockSupports s (6, 9)` — six `true` then nine `false` —
    and the right side is its reverse, nine `false` then six `true`.  Different lists.

    ★ AND THE NARROWING COSTS NOTHING.  `cRev` is `false` on `.ctrl` (see the refuted group at the
    end of the induction), so `ctrls` NEVER GROWS inside this induction — it is a constant, and the
    only call site (`mcz_supports_*`, below) already passes `[]`.  The general-`ctrls` form was
    strictly unused generality that happened to be true.  `deps` stays universally quantified: it
    grows only at `.cif`, which `cRev` also refuses, but it costs nothing to keep. -/
theorem opSupports_reverse (env : VarEnv) (aenv : ArrEnv) :
    ∀ (c : Circ) (off : Nat) (deps : List Nat), cRev c = true →
      opSupports env aenv off [] deps c.reverse
        = (opSupports env aenv off [] deps c).map List.reverse := by
  intro c
  induction c with
  | skip => intro off deps _; rfl
  | X _ => intro off deps _; rfl
  | CX _ _ => intro off deps _; rfl
  | CCX _ _ _ => intro off deps _; rfl
  | H _ => intro off deps _; rfl
  | Rz _ _ => intro off deps _; rfl
  | measure _ _ => intro off deps _; rfl
  | seq a b iha ihb =>
      intro off deps h
      simp only [cRev, Bool.and_eq_true] at h
      show (match opSupports env aenv off [] deps b.reverse,
                  opSupports env aenv off [] deps a.reverse with
            | some x, some y => some (x ++ y) | _, _ => none)
          = (match opSupports env aenv off [] deps a,
                  opSupports env aenv off [] deps b with
            | some x, some y => some (x ++ y) | _, _ => none).map List.reverse
      rw [iha off deps h.1, ihb off deps h.2]
      cases hA : opSupports env aenv off [] deps a <;>
        cases hB : opSupports env aenv off [] deps b <;>
        simp [List.reverse_append]
  | prim _ _ | call _ _ _ | cif _ _ _ | ctrl _ _ _ | embed _ _ _ | ite _ _ _ _ _
  | forRange _ _ _ _ _ | forRangeH _ _ _ _ _ | forRangeDown _ _ _ _ | cifPar _ _ _ _ _ _ =>
      intro _ _ h; simp [cRev] at h

/-! ## §23. THE PER-GADGET SUPPORTS LEDGER — BLOCK 1: THE AND CHAIN.  (ANDCHAIN LANE) -/

def andChainSeed (off anc : Nat) (deps : List Nat) : List Nat :=
  off :: (off + 1) :: (off + anc) :: deps

def andChainCellS (off anc : Nat) (deps : List Nat) (k : Nat) : List Nat :=
  (off + (k + 2)) :: (off + (anc + k)) :: (off + (anc + k + 1)) :: deps

def andChainCell (off anc : Nat) (deps : List Nat) (k : Nat) : Bool × List Nat :=
  (true, andChainCellS off anc deps k)

def andChainSups (off n anc : Nat) (deps : List Nat) : List (Bool × List Nat) :=
  (true, andChainSeed off anc deps) :: (List.range (n - 3)).map (andChainCell off anc deps)

theorem andChainSups_6_6 :
    andChainSups 0 6 6 [] = [(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9])] :=
  rfl

theorem andChainSups_8_0_degenerate :
    andChainSups 0 8 0 []
      = [(true, [0,1,0]), (true, [2,0,1]), (true, [3,1,2]), (true, [4,2,3]), (true, [5,3,4]),
         (true, [6,4,5])] := rfl

theorem andChainSups_3_3 : andChainSups 0 3 3 [] = [(true, [0,1,3])] := rfl

theorem andChain_cell_supports (aenv : ArrEnv) (env : VarEnv) (f : Nat) (anc off : Nat)
    (deps : List Nat) (k : Nat) :
    opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 1) (("j", (GExpr.lit 1).eval env aenv + k) :: env)
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit anc).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit anc).add (GExpr.var "j"))))
      = some [andChainCell off anc deps k] := by
  rw [FormalRV.QParam.elab_CCX]
  show some [((true : Bool), (off + (1 + k + 1)) :: (off + (anc + (1 + k) - 1))
    :: (off + (anc + (1 + k))) :: deps)] = _
  have e1 : 1 + k + 1 = k + 2 := by omega
  have e2 : anc + (1 + k) - 1 = anc + k := by omega
  have e3 : anc + (1 + k) = anc + k + 1 := by omega
  rw [e1, e2, e3]
  rfl

theorem andChain_supports (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr)
    (off : Nat) (deps : List Nat) :
    opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 4) env (Circ.call "andChain" [nE, ancE] MapExpr.idM))
      = some (andChainSups off (nE.eval env aenv) (ancE.eval env aenv) deps) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show opSupports env aenv off [] deps (elabAt groverGenv aenv (f + 1 + 1 + 1 + 1) env
    (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show opSupports env aenv off [] deps (elabAt groverGenv aenv (f + 1 + 1 + 1) env
    (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
      ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))) = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX, FormalRV.QParam.elab_forRange]
  have hseed : ∀ (a b c : Nat), opSupports env aenv off [] deps
      (Circ.CCX (.lit a) (.lit b) (.lit c))
      = some [((true : Bool), (off + a) :: (off + b) :: (off + c) :: deps)] :=
    fun _ _ _ => rfl
  have hloop := opSupports_unrollAsc_map env aenv off [] deps
    (g := fun k => elabAt groverGenv aenv (f + 1)
      (("j", (GExpr.lit 1).eval env aenv + k) :: env)
      (Circ.CCX ((GExpr.var "j").add (.lit 1))
        (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
        ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))
    (e := andChainCell off (ancE.eval env aenv) deps)
    (m := nE.eval env aenv - 3)
    (fun k _ => andChain_cell_supports aenv env f (ancE.eval env aenv) off deps k)
  exact opSupports_seq_eq env aenv off [] deps _ _
    [((true : Bool), andChainSeed off (ancE.eval env aenv) deps)]
    ((List.range (nE.eval env aenv - 3)).map (andChainCell off (ancE.eval env aenv) deps))
    (hseed _ _ _) hloop

theorem andChain_firstTagged (off n anc : Nat) (deps : List Nat) :
    firstTagged (andChainSups off n anc deps) = some (andChainSeed off anc deps) := rfl

theorem andChain_ripple (bound off n anc : Nat) (deps : List Nat)
    (hb : off + anc + (n - 2) < bound) (p : Option (List Nat))
    (hp : ∀ l, p = some l → ∃ v, v ∈ l ∧ v ∈ andChainSeed off anc deps ∧ v < bound) :
    Ripple bound p (andChainSups off n anc deps) := by
  refine ⟨hp, ?_⟩
  have hsh : ∀ k, k + 1 < n - 3 →
      off + (anc + k + 1) ∈ andChainCellS off anc deps k
        ∧ off + (anc + k + 1) ∈ andChainCellS off anc deps (k + 1)
        ∧ off + (anc + k + 1) < bound := by
    intro k hk
    refine ⟨?_, ?_, by omega⟩
    · show off + (anc + k + 1)
        ∈ (off + (k + 2)) :: (off + (anc + k)) :: (off + (anc + k + 1)) :: deps
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · show off + (anc + k + 1)
        ∈ (off + (k + 1 + 2)) :: (off + (anc + (k + 1))) :: (off + (anc + (k + 1) + 1)) :: deps
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  refine Ripple_map_range_chain bound (n - 3) (andChainCellS off anc deps)
    (fun k => off + (anc + k + 1)) hsh (some (andChainSeed off anc deps)) ?_
  intro _ l hl
  obtain rfl : andChainSeed off anc deps = l := Option.some_inj.mp hl
  refine ⟨off + anc, ?_, ?_, by omega⟩
  · show off + anc ∈ off :: (off + 1) :: (off + anc) :: deps
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · show off + anc ∈ (off + (0 + 2)) :: (off + (anc + 0)) :: (off + (anc + 0 + 1)) :: deps
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem andChain_ripple_none (bound off n anc : Nat) (deps : List Nat)
    (hb : off + anc + (n - 2) < bound) :
    Ripple bound none (andChainSups off n anc deps) :=
  andChain_ripple bound off n anc deps hb none (fun _ hl => absurd hl (by simp))

theorem andChain_lastTagged_short (off n anc : Nat) (deps : List Nat) (p : Option (List Nat))
    (hn : n ≤ 3) :
    lastTagged p (andChainSups off n anc deps) = some (andChainSeed off anc deps) := by
  have h : n - 3 = 0 := by omega
  show lastTagged (some (andChainSeed off anc deps))
      ((List.range (n - 3)).map (andChainCell off anc deps)) = _
  rw [h]
  rfl

theorem andChain_lastTagged_long (off n anc : Nat) (deps : List Nat) (p : Option (List Nat))
    (hn : 4 ≤ n) :
    lastTagged p (andChainSups off n anc deps) = some (andChainCellS off anc deps (n - 4)) := by
  have h : n - 3 = (n - 4) + 1 := by omega
  show lastTagged (some (andChainSeed off anc deps))
      ((List.range (n - 3)).map (andChainCell off anc deps)) = _
  rw [h]
  exact lastTagged_map_range_true_succ (andChainCellS off anc deps) (n - 4) _

theorem andChain_lastTagged_mem (bound off n anc : Nat) (deps : List Nat)
    (hb : off + anc + (n - 2) < bound) (p : Option (List Nat)) :
    ∀ l, lastTagged p (andChainSups off n anc deps) = some l → ∃ v, v ∈ l ∧ v < bound := by
  intro l hl
  by_cases hn : 4 ≤ n
  · rw [andChain_lastTagged_long off n anc deps p hn] at hl
    obtain rfl : andChainCellS off anc deps (n - 4) = l := Option.some_inj.mp hl
    exact ⟨off + (anc + (n - 4)), List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega⟩
  · rw [andChain_lastTagged_short off n anc deps p (by omega)] at hl
    obtain rfl : andChainSeed off anc deps = l := Option.some_inj.mp hl
    exact ⟨off + anc, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      by omega⟩

theorem andChain_ripple_palindrome (bound off n anc : Nat) (deps : List Nat)
    (hb : off + anc + (n - 2) < bound) (p : Option (List Nat))
    (hp : ∀ l, p = some l → ∃ v, v ∈ l ∧ v ∈ andChainSeed off anc deps ∧ v < bound) :
    Ripple bound p (andChainSups off n anc deps ++ (andChainSups off n anc deps).reverse) :=
  Ripple_append_reverse bound _ p (andChain_ripple bound off n anc deps hb p hp)
    (andChain_lastTagged_mem bound off n anc deps hb none)

theorem andChain_palindrome_lastTagged (off n anc : Nat) (deps : List Nat)
    (p : Option (List Nat)) :
    lastTagged p (andChainSups off n anc deps ++ (andChainSups off n anc deps).reverse)
      = some (andChainSeed off anc deps) :=
  lastTagged_append_reverse _ p _ (andChain_firstTagged off n anc deps)

theorem andChain_ripple_reverse (bound off n anc : Nat) (deps : List Nat)
    (hb : off + anc + (n - 2) < bound) (p q : Option (List Nat))
    (hp : ∀ l, p = some l → ∃ v, v ∈ l ∧ v ∈ andChainSeed off anc deps ∧ v < bound)
    (hq : ∀ l, lastTagged none (andChainSups off n anc deps) = some l →
            ∀ l', q = some l' → ∃ v, v ∈ l' ∧ v ∈ l ∧ v < bound) :
    Ripple bound q (andChainSups off n anc deps).reverse :=
  Ripple_reverse_gen bound _ p q (andChain_ripple bound off n anc deps hb p hp) hq

theorem andChain_countP (off n anc : Nat) (deps : List Nat) :
    (andChainSups off n anc deps).countP (fun op => op.1) = (n - 3) + 1 := by
  rw [List.countP_eq_length.mpr]
  · simp only [andChainSups, List.length_cons, List.length_map, List.length_range]
  · intro op hop
    simp only [andChainSups, List.mem_cons, List.mem_map] at hop
    rcases hop with rfl | ⟨k, -, rfl⟩ <;> rfl

theorem andChain_countP_of_three_le (off n anc : Nat) (deps : List Nat) (hn : 3 ≤ n) :
    (andChainSups off n anc deps).countP (fun op => op.1) = n - 2 := by
  rw [andChain_countP]; omega

theorem andChain_supports_countP_eq_cost_toff (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (nE ancE : GExpr) (hn : 3 ≤ nE.eval env aenv) :
    (andChainSups 0 (nE.eval env aenv) (ancE.eval env aenv) []).countP (fun op => op.1)
      = ({ t := 7 * (nE.eval env aenv - 2),
           toff := nE.eval env aenv - 2 } : Cost).toff := by
  have h := opSupports_countP_eq_costN_toff
    (elabAt groverGenv aenv (f + 4) env (Circ.call "andChain" [nE, ancE] MapExpr.idM))
    env aenv 0 [] []
  simp only [List.length_nil] at h
  rw [andChain_supports aenv env f nE ancE 0 [], andChain_cost aenv env f nE ancE hn] at h
  simpa using h

/-! ⚠⚠ **`andChain_supports_refused_under_ctrl` WAS HERE AND IS DELETED (2026-08-20).**

It read `opSupports env aenv off (c :: ctrls) deps (elabAt … (call "andChain" …)) = none` — the AND
chain has no layer structure under a quantum control — and it was `rfl`, because a `CCX` under
`n ≥ 1` accumulated controls was outside `xCtrlCost`'s domain and therefore outside this walk's.

Both were re-pointed on 2026-08-20 at what `Circ.toBaseCom` actually emits (`GateLang` §9a;
`Layering.blockSupports`), so the chain HAS a supports list and a real Toffoli depth under a
control — 6 Toffoli blocks per `CCX` instead of 1.

★ It is DELETED rather than inverted because it had zero consumers and its content was entirely the
refusal: the positive statement is `FormalRV.Examples.Grover.Spec.opSupports_isSome_iff_costN_isSome`
composed with `xCtrlCost`'s totality, which is general and already proved.  ⚠ Note what this
closes: `supportsOf` is `(opSupports …).getD []`, so a controlled AND chain used to report
`toffoliDepth = 0` — the `supportsof-getd-makes-every-depth-claim-refusal-satisfiable` vacuity, on
a shipped lane.  Any depth number read off a CONTROLLED Grover block before this date was that
vacuous zero. -/

theorem andChain_ripple_needs_bound :
    Ripple 5 none (andChainSups 0 4 2 []) ∧ ¬ Ripple 2 none (andChainSups 0 4 2 [])
      ∧ layerWidthsOf 5 (andChainSups 0 4 2 []) = [1, 1]
      ∧ layerWidthsOf 2 (andChainSups 0 4 2 []) = [2] := by
  refine ⟨andChain_ripple_none 5 0 4 2 [] (by omega), ?_, ?_, rfl⟩
  · intro h
    obtain ⟨w, hw1, hw2, hw3⟩ := h.2.1 [0, 1, 2] rfl
    have hw2' : w ∈ [2, 2, 3] := hw2
    simp at hw1 hw2'
    omega
  · rw [layerWidthsOf_ripple 5 _ (andChain_ripple_none 5 0 4 2 [] (by omega))]
    rfl

theorem andChain_supports_6_6_measured :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] 4 [] (Circ.call "andChain" [.lit 6, .lit 6] MapExpr.idM))
      = some [(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9])] :=
  (andChain_supports [] [] 0 (.lit 6) (.lit 6) 0 []).trans rfl

theorem andChain_supports_8_0_measured :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] 4 [] (Circ.call "andChain" [.lit 8, .lit 0] MapExpr.idM))
      = some [(true, [0,1,0]), (true, [2,0,1]), (true, [3,1,2]), (true, [4,2,3]), (true, [5,3,4]),
              (true, [6,4,5])] :=
  (andChain_supports [] [] 0 (.lit 8) (.lit 0) 0 []).trans rfl

theorem andChain_supports_3_3_measured :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] 4 [] (Circ.call "andChain" [.lit 3, .lit 3] MapExpr.idM))
      = some [(true, [0,1,3])] :=
  (andChain_supports [] [] 0 (.lit 3) (.lit 3) 0 []).trans rfl

/-! ## §13S.4  `mcz`'s SUPPORTS LEDGER.  (MCZ LANE) -/

def mczKickSup (off nv ancv : Nat) (deps : List Nat) : List Nat :=
  (off + (nv - 1)) :: (off + (ancv + nv - 3)) :: deps

theorem mczKick_isCliff (off nv ancv : Nat) (deps : List Nat) :
    firstTagged [(false, mczKickSup off nv ancv deps)] = none := rfl

theorem mcz_supports_pos (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr)
    (off : Nat) (deps : List Nat) (A : List (Bool × List Nat))
    (hn3 : 3 ≤ nE.eval env aenv)
    (hchain : ∀ g : Nat, opSupports env aenv off [] deps
      (elabAt groverGenv aenv (g + 4) env
        (Circ.call "andChain" [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)]
          MapExpr.idM)) = some A) :
    opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM))
      = some (A ++ ([(false, mczKickSup off (nE.eval env aenv) (ancE.eval env aenv) deps)]
                ++ A.reverse)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  show opSupports env aenv off [] deps
    (elabAt groverGenv aenv (f + 8 + 1) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)) = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 8) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show opSupports env aenv off [] deps (elabAt groverGenv aenv (f + 7 + 1) env
    (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
      (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
        ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
              (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
            (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
        ⨾ Circ.callRev "andChain"
            [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
      (Circ.CZ (.lit 0) (.lit 1)))) = _
  rw [FormalRV.QParam.elab_ite]
  have hb : (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))).eval env aenv = true := by
    simp only [GPred.eval, nexpr_eval, bne_iff_ne, ne_eq]
    omega
  rw [if_pos hb, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  have hA : opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 6) env
        (Circ.call "andChain" [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)]
          MapExpr.idM)) = some A := hchain (f + 2)
  have hB : opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 5) env
        (Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
            (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
          (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))))
      = some [(false, mczKickSup off (nE.eval env aenv) (ancE.eval env aenv) deps)] := rfl
  have hC : opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 5) env
        (Circ.callRev "andChain"
          [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)] MapExpr.idM))
      = some A.reverse := by
    -- ⚠ FUEL SHIFTED BY ONE: `elab_inv` consumed a level (the node was a node); `elab_callRev`
    -- peels a NAME and leaves the call at the same fuel, so both helpers move up one.
    rw [FormalRV.QParam.elab_callRev groverGenv aenv _ env rfl,
      opSupports_reverse env aenv _ off deps (andChain_elab_cRev aenv env (f + 1) _ _),
      hchain (f + 1)]
    rfl
  exact opSupports_seq_eq env aenv off [] deps _ _ A _ hA
    (opSupports_seq_eq env aenv off [] deps _ _ _ _ hB hC)

theorem mcz_supports_two (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr)
    (off : Nat) (deps : List Nat) (hn2 : nE.eval env aenv = 2) :
    opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM))
      = some [(false, (off + 1) :: off :: deps)] := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  show opSupports env aenv off [] deps
    (elabAt groverGenv aenv (f + 8 + 1) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)) = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 8) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show opSupports env aenv off [] deps (elabAt groverGenv aenv (f + 7 + 1) env
    (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
      (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
        ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
              (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
            (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
        ⨾ Circ.callRev "andChain"
            [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
      (Circ.CZ (.lit 0) (.lit 1)))) = _
  rw [FormalRV.QParam.elab_ite]
  have hb : ¬ (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))).eval env aenv = true := by
    simp only [GPred.eval, nexpr_eval, bne_iff_ne, ne_eq, not_not]
    omega
  rw [if_neg hb]
  rfl

theorem mcz_two_no_toffoli (off : Nat) (deps : List Nat) :
    ([(false, (off + 1) :: off :: deps)] : List (Bool × List Nat)).countP (fun op => op.1) = 0 :=
  rfl

theorem mcz_ripple_two (bound : Nat) (off : Nat) (deps : List Nat) (p : Option (List Nat)) :
    Ripple bound p [(false, (off + 1) :: off :: deps)]
      ∧ lastTagged p [(false, (off + 1) :: off :: deps)] = p
      ∧ firstTagged [(false, (off + 1) :: off :: deps)] = none :=
  ⟨trivial, rfl, rfl⟩

theorem mcz_ripple_pos (bound : Nat) (A : List (Bool × List Nat)) (Aseed kick : List Nat)
    (p : Option (List Nat))
    (hAfirst : firstTagged A = some Aseed)
    (hArip : Ripple bound none A)
    (hAturn : ∀ l, lastTagged none A = some l → ∃ w, w ∈ l ∧ w < bound)
    (hp : ∀ l, p = some l → ∃ w, w ∈ l ∧ w ∈ Aseed ∧ w < bound) :
    Ripple bound p (A ++ ([(false, kick)] ++ A.reverse))
      ∧ lastTagged p (A ++ ([(false, kick)] ++ A.reverse)) = some Aseed
      ∧ firstTagged (A ++ ([(false, kick)] ++ A.reverse)) = some Aseed := by
  have hripA : Ripple bound p A := by
    refine Ripple_refront bound A none p hArip ?_
    intro e he l hl
    obtain rfl : Aseed = e := Option.some_inj.mp (hAfirst.symm.trans he)
    exact hp l hl
  refine ⟨Ripple_palindrome_mid bound A [(false, kick)] p rfl hripA hAturn, ?_, ?_⟩
  · rw [lastTagged_palindrome_mid A [(false, kick)] p rfl, hAfirst]; rfl
  · rw [firstTagged_append, hAfirst]; rfl

theorem mcz_ripple_seam (bound : Nat) (A : List (Bool × List Nat)) (Aseed kick : List Nat)
    (hAfirst : firstTagged A = some Aseed)
    (hArip : Ripple bound none A)
    (hAturn : ∀ l, lastTagged none A = some l → ∃ w, w ∈ l ∧ w < bound)
    (hseed : ∃ w, w ∈ Aseed ∧ w < bound) :
    Ripple bound (some Aseed) (A ++ ([(false, kick)] ++ A.reverse))
      ∧ lastTagged (some Aseed) (A ++ ([(false, kick)] ++ A.reverse)) = some Aseed := by
  obtain ⟨w, hw, hwb⟩ := hseed
  obtain ⟨h1, h2, -⟩ := mcz_ripple_pos bound A Aseed kick (some Aseed) hAfirst hArip hAturn
    (fun l hl => by obtain rfl : Aseed = l := Option.some_inj.mp hl; exact ⟨w, hw, hw, hwb⟩)
  exact ⟨h1, h2⟩

theorem mcz_supports_countP (A : List (Bool × List Nat)) (kick : List Nat) :
    (A ++ ([(false, kick)] ++ A.reverse)).countP (fun op => op.1)
      = 2 * A.countP (fun op => op.1) := by
  rw [List.countP_append, List.countP_append, List.countP_reverse]
  have h0 : ([(false, kick)] : List (Bool × List Nat)).countP (fun op => op.1) = 0 := rfl
  rw [h0]
  omega

theorem mcz_supports_ledger (bound : Nat) (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (nE ancE : GExpr) (off : Nat) (deps : List Nat)
    (hn : 2 ≤ nE.eval env aenv)
    (hchain : 3 ≤ nE.eval env aenv →
      ∃ A : List (Bool × List Nat),
        (∀ g : Nat, opSupports env aenv off [] deps
            (elabAt groverGenv aenv (g + 4) env
              (Circ.call "andChain"
                [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)] MapExpr.idM))
          = some A)
        ∧ Ripple bound none A
        ∧ (∃ s, firstTagged A = some s)
        ∧ (∀ l, lastTagged none A = some l → ∃ w, w ∈ l ∧ w < bound)) :
    ∃ S : List (Bool × List Nat),
      opSupports env aenv off [] deps
          (elabAt groverGenv aenv (f + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)) = some S
      ∧ ∀ p : Option (List Nat),
          (∀ l, p = some l → ∀ e, firstTagged S = some e → ∃ w, w ∈ l ∧ w ∈ e ∧ w < bound) →
          Ripple bound p S ∧ lastTagged p S = Option.or (firstTagged S) p := by
  by_cases h3 : 3 ≤ nE.eval env aenv
  · obtain ⟨A, hAval, hArip, ⟨s, hAfirst⟩, hAturn⟩ := hchain h3
    refine ⟨_, mcz_supports_pos aenv env f nE ancE off deps A h3 hAval, ?_⟩
    intro p hp
    have hfS : firstTagged (A ++ ([(false,
        mczKickSup off (nE.eval env aenv) (ancE.eval env aenv) deps)] ++ A.reverse))
        = some s := by
      rw [firstTagged_append, hAfirst]; rfl
    obtain ⟨h1, h2, -⟩ := mcz_ripple_pos bound A s
      (mczKickSup off (nE.eval env aenv) (ancE.eval env aenv) deps) p hAfirst hArip hAturn
      (fun l hl => hp l hl s hfS)
    exact ⟨h1, by rw [h2, hfS]; rfl⟩
  · have hn2 : nE.eval env aenv = 2 := by omega
    refine ⟨_, mcz_supports_two aenv env f nE ancE off deps hn2, ?_⟩
    intro p _
    exact ⟨trivial, rfl⟩

theorem mcz_mid_cliff_negative_control :
    Ripple 10 none [(true, [0, 1, 4])]
      ∧ (∀ l, lastTagged none [(true, [0, 1, 4])] = some l → ∃ w, w ∈ l ∧ w < 10)
      ∧ ¬ Ripple 10 none ([(true, [0, 1, 4])] ++ ([(true, [7, 8, 9])] ++ [(true, [0, 1, 4])])) := by
  refine ⟨⟨fun l hl => absurd hl (by simp), trivial⟩, ?_, ?_⟩
  · intro l hl
    obtain rfl : [0, 1, 4] = l := Option.some_inj.mp hl
    exact ⟨0, by simp, by omega⟩
  · intro h
    have hcat : ([(true, [0, 1, 4])] ++ ([(true, [7, 8, 9])] ++ [(true, [0, 1, 4])]))
        = [(true, [0, 1, 4]), (true, [7, 8, 9]), (true, [0, 1, 4])] := rfl
    rw [hcat] at h
    obtain ⟨w, hw1, hw2, -⟩ := h.2.1 [0, 1, 4] rfl
    simp at hw1 hw2
    omega

theorem mcz_supports_evidence_6 :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 6, GExpr.lit 6] MapExpr.idM))
      = some ([(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9])]
          ++ ([(false, mczKickSup 0 6 6 [])]
              ++ [(true, [0,1,6]), (true, [2,6,7]), (true, [3,7,8]), (true, [4,8,9])].reverse)) :=
  rfl

theorem mcz_supports_evidence_6_off :
    opSupports [] [] 100 [] [88]
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 6, GExpr.lit 6] MapExpr.idM))
      = some ([(true, [100,101,106,88]), (true, [102,106,107,88]), (true, [103,107,108,88]),
               (true, [104,108,109,88])]
          ++ ([(false, mczKickSup 100 6 6 [88])]
              ++ [(true, [100,101,106,88]), (true, [102,106,107,88]), (true, [103,107,108,88]),
                  (true, [104,108,109,88])].reverse)) :=
  rfl

theorem mcz_supports_evidence_3 :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 3, GExpr.lit 3] MapExpr.idM))
      = some ([(true, [0,1,3])] ++ ([(false, mczKickSup 0 3 3 [])]
          ++ [(true, [0,1,3])].reverse)) := rfl

theorem mcz_supports_evidence_degenerate :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 4, GExpr.lit 0] MapExpr.idM))
      = some ([(true, [0,1,0]), (true, [2,0,1])] ++ ([(false, mczKickSup 0 4 0 [])]
          ++ [(true, [0,1,0]), (true, [2,0,1])].reverse)) := rfl

theorem mcz_supports_evidence_2 :
    opSupports [] [] 0 [] []
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 2, GExpr.lit 2] MapExpr.idM))
        = some [(false, (0 + 1) :: 0 :: [])]
      ∧ opSupports [] [] 100 [] [88]
        (elabAt groverGenv [] (8 + 9) [] (Circ.call "mcz" [GExpr.lit 2, GExpr.lit 2] MapExpr.idM))
        = some [(false, (100 + 1) :: 100 :: [88])] := ⟨rfl, rfl⟩

/-! ## §22. THE CLIFFORD BANDS, THE ORACLE AND THE DIFFUSION.  (BANDS LANE) -/

def CliffOnly (L : List (Bool × List Nat)) : Prop := ∀ op ∈ L, op.1 = false

theorem CliffOnly_nil : CliffOnly [] := by
  intro op hop; exact absurd hop (by simp)

theorem CliffOnly_cons {s : List Nat} {t : List (Bool × List Nat)} (ht : CliffOnly t) :
    CliffOnly ((false, s) :: t) := by
  intro op hop
  rcases List.mem_cons.mp hop with rfl | h
  · rfl
  · exact ht op h

theorem CliffOnly_singleton (s : List Nat) : CliffOnly [(false, s)] :=
  CliffOnly_cons CliffOnly_nil

theorem CliffOnly_append {x y : List (Bool × List Nat)} (hx : CliffOnly x) (hy : CliffOnly y) :
    CliffOnly (x ++ y) := by
  intro op hop
  rcases List.mem_append.mp hop with h | h
  · exact hx op h
  · exact hy op h

theorem CliffOnly_foldl_range (L : Nat → List (Bool × List Nat)) :
    ∀ (m : Nat), (∀ k, k < m → CliffOnly (L k)) →
      ∀ acc, CliffOnly acc → CliffOnly ((List.range m).foldl (fun a k => a ++ L k) acc) := by
  intro m
  induction m with
  | zero => intro _ acc hacc; exact hacc
  | succ j ih =>
      intro hall acc hacc
      have hrange : (List.range (j + 1)).foldl (fun a k => a ++ L k) acc
          = ((List.range j).foldl (fun a k => a ++ L k) acc) ++ L j := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hrange]
      exact CliffOnly_append (ih (fun k hk => hall k (Nat.lt_succ_of_lt hk)) acc hacc)
        (hall j (Nat.lt_succ_self j))

theorem cliffBlock_ripple (bound : Nat) (S : List (Bool × List Nat)) (p : Option (List Nat))
    (h : CliffOnly S) : Ripple bound p S ∧ lastTagged p S = p :=
  ⟨Ripple_of_all_cliff bound S h p, lastTagged_of_all_cliff S h p⟩

theorem Ripple_cliff_wrap (bound : Nat) (A M B : List (Bool × List Nat)) (p : Option (List Nat))
    (hA : CliffOnly A) (hB : CliffOnly B) :
    Ripple bound p (A ++ (M ++ B)) ↔ Ripple bound p M := by
  rw [Ripple_append bound A (M ++ B) p, Ripple_append bound M B (lastTagged p A),
    lastTagged_of_all_cliff A hA p]
  constructor
  · intro h; exact h.2.1
  · intro h
    exact ⟨Ripple_of_all_cliff bound A hA p, h,
      Ripple_of_all_cliff bound B hB (lastTagged p M)⟩

theorem lastTagged_cliff_wrap (A M B : List (Bool × List Nat)) (p : Option (List Nat))
    (hA : CliffOnly A) (hB : CliffOnly B) :
    lastTagged p (A ++ (M ++ B)) = lastTagged p M := by
  rw [lastTagged_append, lastTagged_append, lastTagged_of_all_cliff A hA p,
    lastTagged_of_all_cliff B hB (lastTagged p M)]

theorem cliffBand_supports (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (g : Nat → Circ) (m : Nat)
    (h : ∀ k, k < m → ∃ Lk, opSupports env aenv off ctrls deps (g k) = some Lk ∧ CliffOnly Lk) :
    ∃ S, opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m) = some S
      ∧ CliffOnly S := by
  refine ⟨(List.range m).foldl
      (fun a k => a ++ (opSupports env aenv off ctrls deps (g k)).getD []) [], ?_, ?_⟩
  · refine opSupports_unrollAsc env aenv off ctrls deps g
      (fun k => (opSupports env aenv off ctrls deps (g k)).getD []) m (fun k hk => ?_)
    obtain ⟨Lk, h1, _⟩ := h k hk
    show opSupports env aenv off ctrls deps (g k)
      = some ((opSupports env aenv off ctrls deps (g k)).getD [])
    rw [h1]; rfl
  · refine CliffOnly_foldl_range _ m (fun k hk => ?_) [] CliffOnly_nil
    obtain ⟨Lk, h1, h2⟩ := h k hk
    show CliffOnly ((opSupports env aenv off ctrls deps (g k)).getD [])
    rw [h1]; exact h2

theorem hBand_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (nE : GExpr) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 2) env
          (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))) = some S ∧ CliffOnly S := by
  rw [FormalRV.QParam.elab_forRange]
  refine cliffBand_supports env aenv off [] deps _ _ (fun k _ => ?_)
  refine ⟨[(false, (off + ((GExpr.lit 0).eval env aenv + k)) :: deps)], ?_,
    CliffOnly_singleton _⟩
  rw [FormalRV.QParam.elab_H]; rfl

theorem xBand_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (nE : GExpr) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 2) env
          (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))) = some S ∧ CliffOnly S := by
  rw [FormalRV.QParam.elab_forRange]
  refine cliffBand_supports env aenv off [] deps _ _ (fun k _ => ?_)
  refine ⟨[(false, (off + ((GExpr.lit 0).eval env aenv + k)) :: deps)], ?_,
    CliffOnly_singleton _⟩
  rw [FormalRV.QParam.elab_X]; rfl

theorem xMask_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (nE : GExpr) (sv : Nat) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 3) env
          (Circ.forRange "i" (.lit 0) nE
            (Circ.ite (GPred.testBit (.lit sv) (.var "i")) Circ.skip (Circ.X (.var "i")))))
      = some S ∧ CliffOnly S := by
  rw [FormalRV.QParam.elab_forRange]
  refine cliffBand_supports env aenv off [] deps _ _ (fun k _ => ?_)
  rw [FormalRV.QParam.elab_ite]
  by_cases hk : sv.testBit k = true
  · rw [if_pos (show (GPred.testBit (GExpr.lit sv) (GExpr.var "i")).eval
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv = true from by
        simpa [GPred.eval, nexpr_eval] using hk)]
    exact ⟨[], rfl, CliffOnly_nil⟩
  · rw [if_neg (show ¬ (GPred.testBit (GExpr.lit sv) (GExpr.var "i")).eval
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv = true from by
        simpa [GPred.eval, nexpr_eval] using hk)]
    exact ⟨[(false, (off + ((GExpr.lit 0).eval env aenv + k)) :: deps)], rfl,
      CliffOnly_singleton _⟩

/-- ⚠ **THE CELL IS `Circ.mzInto`, NOT `Circ.mzRecord`, AND IT IS TWO OPS, NOT THREE.**

    `mzRecord q r` = `measure q q ⨾ cif q (CX q r ⨾ X q)` walked as THREE support entries — the
    self-measurement `[q, q]`, the copy `[q, r, q]` (the extra `q` is the `cif` guard, which
    `opSupports` pushes onto `deps`), and the reset `[q, q]`.

    `mzInto q r` = `measure q r ⨾ cif r (X q)` walks as TWO, both `[q, r] ++ deps`: the measurement
    writes the record slot directly (`GateLangLower.lean`'s `.measure` arm honours the record
    index) so the `CX` copy is gone.  One fewer Clifford per released qubit; the ENTRY SHAPE is
    otherwise unchanged, both entries are still `false`-tagged, and the `Circ.wires` set of the
    cell is the same `{q, r}` — which is why nothing downstream of `CliffOnly` moves. -/
theorem mzInto_cell_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (qE rE : GExpr) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 4) env (Circ.mzInto qE rE)) = some S ∧ CliffOnly S := by
  refine ⟨[(false, (off + qE.eval env aenv) :: (off + rE.eval env aenv) :: deps),
           (false, (off + qE.eval env aenv) :: (off + rE.eval env aenv) :: deps)], rfl, ?_⟩
  exact CliffOnly_cons (CliffOnly_singleton _)

theorem recordBand_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (nE recE : GExpr) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 5) env
          (Circ.forRange "i" (.lit 0) nE (Circ.mzInto (.var "i") (recE.add (.var "i")))))
      = some S ∧ CliffOnly S := by
  rw [FormalRV.QParam.elab_forRange]
  refine cliffBand_supports env aenv off [] deps _ _ (fun k _ => ?_)
  exact mzInto_cell_supports aenv (("i", (GExpr.lit 0).eval env aenv + k) :: env) f off deps
    (.var "i") (recE.add (.var "i"))

theorem groverOracle_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (nE sE ancE : GExpr) (M : List (Bool × List Nat))
    (hM : opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env
          (Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM))
      = some M) :
    ∃ A B, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 12) env
          (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) = some (A ++ (M ++ B))
      ∧ CliffOnly A ∧ CliffOnly B := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines
  show ∃ A B, opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 11 + 1) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) = some (A ++ (M ++ B))
    ∧ CliffOnly A ∧ CliffOnly B
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ∃ A B, opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 10 + 1) env
        (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
            (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
              (Circ.X (.var "i")))
          ⨾ Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
          ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
              (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
                (Circ.X (.var "i"))))) = some (A ++ (M ++ B))
    ∧ CliffOnly A ∧ CliffOnly B
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  obtain ⟨A, hA, hAc⟩ := xMask_supports aenv env (f + 7) off deps
    (.lit (nE.eval env aenv)) (sE.eval env aenv)
  obtain ⟨B, hB, hBc⟩ := xMask_supports aenv env (f + 6) off deps
    (.lit (nE.eval env aenv)) (sE.eval env aenv)
  exact ⟨A, B, opSupports_seq_eq env aenv off [] deps _ _ A (M ++ B) hA
    (opSupports_seq_eq env aenv off [] deps _ _ M B hM hB), hAc, hBc⟩

theorem groverDiffusion_supports (aenv : ArrEnv) (env : VarEnv) (f off : Nat) (deps : List Nat)
    (M : List (Bool × List Nat))
    (hM : opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env
          (Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM)) = some M) :
    ∃ A B, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 12) env FormalRV.QParamSpec.Programs.groverDiffusion)
      = some (A ++ (M ++ B)) ∧ CliffOnly A ∧ CliffOnly B := by
  show ∃ A B, opSupports env aenv off [] deps
      (elabAt groverGenv aenv (f + 11 + 1) env
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
          ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))) = some (A ++ (M ++ B))
    ∧ CliffOnly A ∧ CliffOnly B
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  obtain ⟨H1, hH1, hH1c⟩ := hBand_supports aenv env (f + 9) off deps (.var "n")
  obtain ⟨X1, hX1, hX1c⟩ := xBand_supports aenv env (f + 8) off deps (.var "n")
  obtain ⟨X2, hX2, hX2c⟩ := xBand_supports aenv env (f + 6) off deps (.var "n")
  obtain ⟨H2, hH2, hH2c⟩ := hBand_supports aenv env (f + 6) off deps (.var "n")
  have hstep := opSupports_seq_eq env aenv off [] deps _ _ H1 (X1 ++ (M ++ (X2 ++ H2))) hH1
    (opSupports_seq_eq env aenv off [] deps _ _ X1 (M ++ (X2 ++ H2)) hX1
      (opSupports_seq_eq env aenv off [] deps _ _ M (X2 ++ H2) hM
        (opSupports_seq_eq env aenv off [] deps _ _ X2 H2 hX2 hH2)))
  refine ⟨H1 ++ X1, X2 ++ H2, ?_, CliffOnly_append hH1c hX1c, CliffOnly_append hX2c hH2c⟩
  rw [List.append_assoc H1 X1 (M ++ (X2 ++ H2))]
  exact hstep

theorem groverOracle_ripple (bound : Nat) (aenv : ArrEnv) (env : VarEnv) (f off : Nat)
    (deps : List Nat) (nE sE ancE : GExpr) (M : List (Bool × List Nat)) (p : Option (List Nat))
    (hM : opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env
          (Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM))
      = some M)
    (hrip : Ripple bound p M) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 12) env
          (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) = some S
      ∧ Ripple bound p S ∧ lastTagged p S = lastTagged p M := by
  obtain ⟨A, B, hS, hAc, hBc⟩ := groverOracle_supports aenv env f off deps nE sE ancE M hM
  exact ⟨A ++ (M ++ B), hS, (Ripple_cliff_wrap bound A M B p hAc hBc).mpr hrip,
    lastTagged_cliff_wrap A M B p hAc hBc⟩

theorem groverDiffusion_ripple (bound : Nat) (aenv : ArrEnv) (env : VarEnv) (f off : Nat)
    (deps : List Nat) (M : List (Bool × List Nat)) (p : Option (List Nat))
    (hM : opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 9) env
          (Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM)) = some M)
    (hrip : Ripple bound p M) :
    ∃ S, opSupports env aenv off [] deps
        (elabAt groverGenv aenv (f + 12) env FormalRV.QParamSpec.Programs.groverDiffusion) = some S
      ∧ Ripple bound p S ∧ lastTagged p S = lastTagged p M := by
  obtain ⟨A, B, hS, hAc, hBc⟩ := groverDiffusion_supports aenv env f off deps M hM
  exact ⟨A ++ (M ++ B), hS, (Ripple_cliff_wrap bound A M B p hAc hBc).mpr hrip,
    lastTagged_cliff_wrap A M B p hAc hBc⟩

/-- ⚠⚠ **INVERTED 2026-08-20 — was `band_ctrls_negative_control`, `… = none`.**

    A controlled `H` used to be refused by both cost walks and by this one.  `Circ.toBaseCom`
    emits it — one `controlled_R` block, `{ cliff := 2, rot := 4 }` — so the layering walk emits
    one untagged (non-Toffoli) operation for it.

    ★ IT IS STILL AN ATTRIBUTABLE NEGATIVE CONTROL, and a sharper one: the control does not add a
    Toffoli LAYER (the block is tagged `false`), but it DOES add the control wire to the support,
    so the `H` now serialises against anything touching wire `q`.  The old version could only say
    "refused"; this one says what the control costs in the schedule. -/
theorem band_ctrls_H_is_one_untagged_block (env : VarEnv) (aenv : ArrEnv) (off q : Nat)
    (deps : List Nat) :
    opSupports env aenv off [q] deps (Circ.H (.lit 0))
      = some [(false, (off + 0) :: ([q] ++ deps))] := rfl

/-! ## §21.1. THE `k`-LOOP RUNG.  (KLOOP LANE) -/

def groverIterBody : Circ :=
  Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
    ⨾ FormalRV.QParamSpec.Programs.groverDiffusion

theorem groverIterBody_eq :
    groverIterBody
      = (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion) := rfl

/-- ⚠ **THE RECORD SLOT IS `(rec + n) + i`, NOT `rec + i`** (2026-08-17: the classical register is
    PRIVATE and 0-BASED at the surface, and `FormalRV/QParamSpec/Parser.lean` resolves a PROGRAM's `c[k]` to
    the physical wire `<program qubits> + k`; Grover's program width is `rec + n`, so the record
    band sits immediately above the data band).  This `rfl` is the drift detector against the
    shipped `FormalRV.QParamSpec.Programs.grover`: if the parse of `GroverLegacy.prog` ever stops having this
    shape, THIS line fails, not something downstream. -/
theorem groverProg_kLoop_eq :
    groverProg = (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "t" (.lit 0) (.var "k") groverIterBody
      ⨾ Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i")))) := rfl

theorem kLoop_ripple (bound : Nat) (aenv : ArrEnv) (env : VarEnv) (f off : Nat)
    (ctrls deps : List Nat) (B : List (Bool × List Nat))
    (hcell : ∀ j, j < (GExpr.var "k").eval env aenv →
      opSupports env aenv off ctrls deps
        (elabAt groverGenv aenv (f + 14) (("t", j) :: env) groverIterBody) = some B)
    (hrip : Ripple bound none B)
    (hseam : ∀ e, lastTagged none B = some e → ∀ fr, firstTagged B = some fr →
      ∃ w, w ∈ e ∧ w ∈ fr ∧ w < bound) :
    opSupports env aenv off ctrls deps
        (elabAt groverGenv aenv (f + 15) env
          (Circ.forRange "t" (.lit 0) (.var "k") groverIterBody))
        = some ((List.range ((GExpr.var "k").eval env aenv)).foldl (fun a _ => a ++ B) [])
      ∧ Ripple bound none
          ((List.range ((GExpr.var "k").eval env aenv)).foldl (fun a _ => a ++ B) [])
      ∧ lastTagged none
          ((List.range ((GExpr.var "k").eval env aenv)).foldl (fun a _ => a ++ B) [])
        = (if (GExpr.var "k").eval env aenv = 0 then none else lastTagged none B) := by
  have h0 : (GExpr.lit 0).eval env aenv = 0 := rfl
  show opSupports env aenv off ctrls deps
      (elabAt groverGenv aenv (f + 14 + 1) env
        (Circ.forRange "t" (.lit 0) (.var "k") groverIterBody)) = _ ∧ _ ∧ _
  rw [FormalRV.QParam.elab_forRange, h0, Nat.sub_zero]
  have hfun : (fun j => elabAt groverGenv aenv (f + 14) (("t", 0 + j) :: env) groverIterBody)
      = (fun j => elabAt groverGenv aenv (f + 14) (("t", j) :: env) groverIterBody) := by
    funext j; rw [Nat.zero_add]
  rw [hfun]
  exact Ripple_unrollAsc_repeat bound env aenv off ctrls deps _ B _ hcell hrip hseam

theorem kLoop_supports_at_k_zero (aenv : ArrEnv) (env : VarEnv) (f off : Nat)
    (ctrls deps : List Nat) (b : Circ) (hk : (GExpr.var "k").eval env aenv = 0) :
    opSupports env aenv off ctrls deps
      (elabAt groverGenv aenv (f + 1) env (Circ.forRange "t" (.lit 0) (.var "k") b)) = some [] := by
  rw [FormalRV.QParam.elab_forRange, hk]
  rfl

theorem grover_ripple_at_k_zero (n s anc rec : Nat) (hn : 2 ≤ n) :
    Ripple (Circ.wireBound (groverEnv n 0 s anc rec) [] (groverElab n 0 s anc rec) + 1) none
      (supportsOf (groverEnv n 0 s anc rec) [] (groverElab n 0 s anc rec)) := by
  refine Ripple_of_countP_zero _ _ ?_ none
  rw [grover_supports_toffCount n 0 s anc rec hn]
  simp

theorem grover_ripple_at_n_two (k s anc rec : Nat) :
    Ripple (Circ.wireBound (groverEnv 2 k s anc rec) [] (groverElab 2 k s anc rec) + 1) none
      (supportsOf (groverEnv 2 k s anc rec) [] (groverElab 2 k s anc rec)) := by
  refine Ripple_of_countP_zero _ _ ?_ none
  rw [grover_supports_toffCount 2 k s anc rec (Nat.le_refl 2)]
  simp

end FormalRV.Examples.Grover.Spec






/-! ═══════════════════════════════════════════════════════════════════════════════════════════
    PART 2 — THE ASSEMBLY.
    ═══════════════════════════════════════════════════════════════════════════════════════════ -/

namespace FormalRV.Examples.Grover.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.Layering
open FormalRV.Shor.Program.Layering.Serial

set_option maxRecDepth 40000

/-! ### §24.1  THE SUPPORTS WALK DOES NOT READ THE ENVIRONMENT ON A GROUND ELABORATE. -/

theorem eval_lit_env_irrel (aenv : ArrEnv) (env env' : VarEnv) (q : GExpr)
    (h : FormalRV.QParam.isLitE q = true) : q.eval env aenv = q.eval env' aenv := by
  cases q <;> first | rfl | (simp [FormalRV.QParam.isLitE] at h)

theorem opSupports_env_irrel (aenv : ArrEnv) (env env' : VarEnv) : ∀ (c : Circ),
    FormalRV.QParam.isGround c = true → ∀ (off : Nat) (ctrls deps : List Nat),
      opSupports env aenv off ctrls deps c = opSupports env' aenv off ctrls deps c := by
  intro c
  induction c generalizing env env' with
  | skip => intro _ _ _ _; rfl
  | X q =>
      intro h off ctrls deps
      simp only [opSupports, eval_lit_env_irrel aenv env env' q h]
  | CX a b =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' a h.1,
        eval_lit_env_irrel aenv env env' b h.2]
  | CCX a b c =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' a h.1.1,
        eval_lit_env_irrel aenv env env' b h.1.2, eval_lit_env_irrel aenv env env' c h.2]
  | H q =>
      intro h off ctrls deps
      simp only [opSupports, eval_lit_env_irrel aenv env env' q h]
  | Rz q r =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' q h.1]
  | measure q c =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' q h.1,
        eval_lit_env_irrel aenv env env' c h.2]
  | prim _ _ => intro _ _ _ _; rfl
  | cif ce b ih =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' ce h.1, ih env env' h.2]
  | ctrl q b ih =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' q h.1, ih env env' h.2]
  | embed o b ih =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, eval_lit_env_irrel aenv env env' o h.1, ih env env' h.2]
  | seq a b iha ihb =>
      intro h off ctrls deps
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      simp only [opSupports, iha env env' h.1, ihb env env' h.2]
  -- a ground record parity: literal count, tables reading only the binder, a ground body
  | cifPar v n c q b ih =>
      intro h off ctrls deps
      obtain ⟨hn, hc, hq, -, hb⟩ := FormalRV.QParam.isGround_cifPar_parts h
      have hqk : ∀ j : Nat, q.eval ((v, j) :: env) aenv = q.eval ((v, j) :: env') aenv :=
        fun j ↦ (hq j env aenv).trans (hq j env' aenv).symm
      have hck : ∀ j : Nat, c.eval ((v, j) :: env) aenv = c.eval ((v, j) :: env') aenv :=
        fun j ↦ (hc j env aenv).trans (hc j env' aenv).symm
      have hbk : ∀ (x off : Nat) (ctrls deps : List Nat),
          opSupports ((v, x) :: env) aenv off ctrls deps b
            = opSupports ((v, x) :: env') aenv off ctrls deps b :=
        fun x ↦ ih _ _ hb
      simp only [opSupports, eval_lit_env_irrel aenv env env' n hn,
        eval_lit_env_irrel aenv env env' (GExpr.lit 0) rfl, hqk, hck, hbk]
  | call _ _ _ | ite _ _ _ _ _ | forRange _ _ _ _ _ | forRangeH _ _ _ _ _
  | forRangeDown _ _ _ _ => intro h; simp [FormalRV.QParam.isGround] at h

/-! ### §24.2  ★★★ THE MISSING RUNG: EVERY WIRE OF A SUPPORT ENTRY IS A WIRE OF THE CIRCUIT. -/

theorem opSupports_mem_wires (env : VarEnv) (aenv : ArrEnv) : ∀ (c : Circ),
    FormalRV.QParam.isGround c = true → ∀ (off : Nat) (ctrls deps : List Nat)
      (L : List (Bool × List Nat)), opSupports env aenv off ctrls deps c = some L →
      ∀ e ∈ L, ∀ w ∈ e.2,
        (∃ x, x ∈ Circ.wires env aenv c ∧ w = off + x) ∨ w ∈ ctrls ∨ w ∈ deps := by
  intro c
  induction c generalizing env with
  | skip =>
      intro _ off ctrls deps L hL e he _ _
      obtain rfl : ([] : List (Bool × List Nat)) = L := Option.some_inj.mp hL
      exact absurd he (by simp)
  | X q =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + q.eval env aenv) :: (ctrls ++ deps) := by
        rcases ctrls with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, ct⟩⟩⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨q.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_append.mp h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
  | CX a b =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + a.eval env aenv) :: (off + b.eval env aenv) :: (ctrls ++ deps) := by
        rcases ctrls with _ | ⟨c1, _ | ⟨c2, ct⟩⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨a.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_cons.mp h with rfl | h2
        · exact Or.inl ⟨b.eval env aenv, by simp [Circ.wires], rfl⟩
        · rcases List.mem_append.mp h2 with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h')
  | CCX a b c =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + a.eval env aenv) :: (off + b.eval env aenv)
          :: (off + c.eval env aenv) :: (ctrls ++ deps) := by
        rcases ctrls with _ | ⟨c1, ct⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨a.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_cons.mp h with rfl | h2
        · exact Or.inl ⟨b.eval env aenv, by simp [Circ.wires], rfl⟩
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact Or.inl ⟨c.eval env aenv, by simp [Circ.wires], rfl⟩
          · rcases List.mem_append.mp h3 with h' | h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr h')
  -- ⚠ 2026-08-20: the support shape here CHANGED.  `opSupports`' `.H` arm used to be defined only
  -- at `ctrls = []` (support `q :: deps`); it is now total, and above depth 0 the accumulated
  -- controls appear in the support like every other gate's.  `[] ++ deps` is `deps`, so the
  -- uniform `ctrls ++ deps` covers the old case too.
  | H q =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + q.eval env aenv) :: (ctrls ++ deps) := by
        rcases ctrls with _ | ⟨c1, _ | ⟨c2, ct⟩⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨q.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_append.mp h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
  | Rz q r =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + q.eval env aenv) :: (ctrls ++ deps) := by
        rcases ctrls with _ | ⟨c1, _ | ⟨c2, ct⟩⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨q.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_append.mp h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
  | measure q c =>
      intro _ off ctrls deps L hL e he w hw
      have hs : e.2 = (off + q.eval env aenv) :: (off + c.eval env aenv) :: deps := by
        rcases ctrls with _ | ⟨c1, ct⟩ <;>
          first
            | (obtain rfl := Option.some_inj.mp hL
               simp only [List.mem_singleton] at he
               rw [he]
               try simp)
            | (obtain rfl := Option.some_inj.mp hL
               exact FormalRV.Shor.Program.Layering.mem_blockSupports_snd he)
            | (have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
               simp at hnone)
      rw [hs] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl ⟨q.eval env aenv, by simp [Circ.wires], rfl⟩
      · rcases List.mem_cons.mp h with rfl | h2
        · exact Or.inl ⟨c.eval env aenv, by simp [Circ.wires], rfl⟩
        · exact Or.inr (Or.inr h2)
  | prim _ _ =>
      intro _ _ _ _ L hL
      have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
      simp at hnone
  | cif ce b ih =>
      intro h off ctrls deps L hL e he w hw
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      have hL' : opSupports env aenv off [] ((off + ce.eval env aenv) :: deps) b = some L := by
        rcases ctrls with _ | ⟨c1, ct⟩
        · exact hL
        · have hnone : (none : Option (List (Bool × List Nat))) = some L := hL
          simp at hnone
      rcases ih env h.2 off [] ((off + ce.eval env aenv) :: deps) L hL' e he w hw with
        ⟨x, hx, rfl⟩ | hc | hd
      · exact Or.inl ⟨x, by simp [Circ.wires]; exact Or.inr hx, rfl⟩
      · exact absurd hc (by simp)
      · rcases List.mem_cons.mp hd with rfl | h'
        · exact Or.inl ⟨ce.eval env aenv, by simp [Circ.wires], rfl⟩
        · exact Or.inr (Or.inr h')
  | ctrl q b ih =>
      intro h off ctrls deps L hL e he w hw
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      have hL' : opSupports env aenv off ((off + q.eval env aenv) :: ctrls) deps b = some L := hL
      rcases ih env h.2 off ((off + q.eval env aenv) :: ctrls) deps L hL' e he w hw with
        ⟨x, hx, rfl⟩ | hc | hd
      · exact Or.inl ⟨x, by simp [Circ.wires]; exact Or.inr hx, rfl⟩
      · rcases List.mem_cons.mp hc with rfl | h'
        · exact Or.inl ⟨q.eval env aenv, by simp [Circ.wires], rfl⟩
        · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr hd)
  | embed o b ih =>
      intro h off ctrls deps L hL e he w hw
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      have hL' : opSupports env aenv (off + o.eval env aenv) ctrls deps b = some L := hL
      rcases ih env h.2 (off + o.eval env aenv) ctrls deps L hL' e he w hw with
        ⟨x, hx, rfl⟩ | hc | hd
      · refine Or.inl ⟨o.eval env aenv + x, ?_, by omega⟩
        show o.eval env aenv + x ∈ (b.wires env aenv).map (fun w => o.eval env aenv + w)
        exact List.mem_map_of_mem hx
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hd)
  | seq a b iha ihb =>
      intro h off ctrls deps L hL e he w hw
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      have hL' : (match opSupports env aenv off ctrls deps a,
                        opSupports env aenv off ctrls deps b with
                  | some x, some y => some (x ++ y)
                  | _, _ => none) = some L := hL
      cases hA : opSupports env aenv off ctrls deps a with
      | none =>
          rw [hA] at hL'
          have hnone : (none : Option (List (Bool × List Nat))) = some L := hL'
          simp at hnone
      | some x =>
          cases hB : opSupports env aenv off ctrls deps b with
          | none =>
              rw [hA, hB] at hL'
              have hnone : (none : Option (List (Bool × List Nat))) = some L := hL'
              simp at hnone
          | some y =>
              have hxy : x ++ y = L := by
                rw [hA, hB] at hL'; exact Option.some_inj.mp hL'
              rw [← hxy] at he
              rcases List.mem_append.mp he with h1 | h1
              · rcases iha env h.1 off ctrls deps x hA e h1 w hw with ⟨z, hz, rfl⟩ | hc | hd
                · exact Or.inl ⟨z, List.mem_append_left _ hz, rfl⟩
                · exact Or.inr (Or.inl hc)
                · exact Or.inr (Or.inr hd)
              · rcases ihb env h.2 off ctrls deps y hB e h1 w hw with ⟨z, hz, rfl⟩ | hc | hd
                · exact Or.inl ⟨z, List.mem_append_right _ hz, rfl⟩
                · exact Or.inr (Or.inl hc)
                · exact Or.inr (Or.inr hd)
  -- a ground record parity: the body is walked once under the binder, and a parity's footprint
  -- holds the body at `v = 0`; the body is ground, so its wires do not depend on the binder
  | cifPar v n c q b ih =>
      intro h off ctrls deps L hL e he w hw
      obtain ⟨-, -, -, hkp, hb⟩ := FormalRV.QParam.isGround_cifPar_parts h
      have hpb : Circ.parBody b = true := by
        simp only [FormalRV.QParam.parKeeps, Bool.and_eq_true] at hkp; exact hkp.1
      simp only [opSupports, List.range_one, List.foldl_cons, List.foldl_nil] at hL
      obtain ⟨Y, hY, hLY⟩ : ∃ Y, opSupports ((v, (GExpr.lit 0).eval env aenv + 0) :: env) aenv
          off ctrls ((List.range (n.eval env aenv)).filterMap (fun j =>
            if q.eval ((v, j) :: env) aenv then some (off + c.eval ((v, j) :: env) aenv)
            else none) ++ deps) b = some Y ∧ L = [] ++ Y := by
        cases hB : opSupports ((v, (GExpr.lit 0).eval env aenv + 0) :: env) aenv off ctrls
            ((List.range (n.eval env aenv)).filterMap (fun j =>
              if q.eval ((v, j) :: env) aenv then some (off + c.eval ((v, j) :: env) aenv)
              else none) ++ deps) b with
        | none => rw [hB] at hL; simp at hL
        | some Y => rw [hB] at hL; exact ⟨Y, rfl, (Option.some.inj hL).symm⟩
      rw [hLY, List.nil_append] at he
      rcases ih _ hb off ctrls _ Y hY e he w hw with ⟨x, hx, rfl⟩ | hc' | hd
      · refine Or.inl ⟨x, (FormalRV.Contract.CircIR.mem_wires_cifPar env aenv v n c q b x).mpr
          (Or.inl ?_), rfl⟩
        rwa [FormalRV.QParam.parLeaf_wires_env aenv _
          ((v, (GExpr.lit 0).eval env aenv + 0) :: env) b hpb hb]
      · exact Or.inr (Or.inl hc')
      · rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨j, hj, hjw⟩ := List.mem_filterMap.mp hd
          by_cases hqj : q.eval ((v, j) :: env) aenv = true
          · rw [if_pos hqj, Option.some.injEq] at hjw
            exact Or.inl ⟨c.eval ((v, j) :: env) aenv,
              (FormalRV.Contract.CircIR.mem_wires_cifPar env aenv v n c q b _).mpr
                (Or.inr ⟨j, List.mem_range.mp hj, hqj, Or.inl rfl⟩), hjw.symm⟩
          · rw [if_neg hqj] at hjw; exact absurd hjw (by simp)
        · exact Or.inr (Or.inr hd)
  | call _ _ _ | ite _ _ _ _ _ | forRange _ _ _ _ _ | forRangeH _ _ _ _ _
  | forRangeDown _ _ _ _ => intro h; simp [FormalRV.QParam.isGround] at h

/-- ★★ **A SUPPORT WIRE IS BELOW THE BOARD**, at the top of the walk.  This is the rung the four
    block lanes left open: every `w < bound` side condition in the ledger is discharged from it. -/
theorem supports_wire_succ_le_wireBound (env : VarEnv) (aenv : ArrEnv) (c : Circ)
    (hg : FormalRV.QParam.isGround c = true) (L : List (Bool × List Nat))
    (hL : opSupports env aenv 0 [] [] c = some L) (e : Bool × List Nat) (he : e ∈ L)
    (w : Nat) (hw : w ∈ e.2) : w + 1 ≤ Circ.wireBound env aenv c := by
  rcases opSupports_mem_wires env aenv c hg 0 [] [] L hL e he w hw with ⟨x, hx, hwx⟩ | hc | hd
  · have : w = x := by omega
    subst this
    exact mem_le_foldl_max (fun v => v + 1) (Circ.wires env aenv c) 0 w hx
  · exact absurd hc (by simp)
  · exact absurd hd (by simp)

/-! ### §24.3  Frontier of a Clifford-wrapped block. -/

theorem firstTagged_of_all_cliff : ∀ (L : List (Bool × List Nat)),
    CliffOnly L → firstTagged L = none := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons a t ih =>
      intro hall
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih (fun op hop => hall op (List.mem_cons_of_mem _ hop))
      · exact absurd (hall (true, s) (List.mem_cons_self ..)) (by simp)

theorem firstTagged_cliff_wrap (A M B : List (Bool × List Nat))
    (hA : CliffOnly A) (hB : CliffOnly B) :
    firstTagged (A ++ (M ++ B)) = firstTagged M := by
  rw [firstTagged_append, firstTagged_append, firstTagged_of_all_cliff A hA,
    firstTagged_of_all_cliff B hB]
  cases firstTagged M <;> rfl

/-! ### §24.4  THE `mcz` BLOCK AT GROVER'S PARAMETERS. -/

/-- The supports of ONE `mcz` at Grover's layout: the AND chain, the Clifford phase kick, the
    chain reversed.  Both `mcz` calls of an iteration — the oracle's and the diffusion's — produce
    this SAME list, which is what makes the block-to-block seam uniform. -/
def groverM (n anc : Nat) : List (Bool × List Nat) :=
  andChainSups 0 n anc []
    ++ ([(false, mczKickSup 0 n anc [])] ++ (andChainSups 0 n anc []).reverse)

theorem groverM_firstTagged (n anc : Nat) :
    firstTagged (groverM n anc) = some (andChainSeed 0 anc []) := by
  rw [groverM, firstTagged_append, andChain_firstTagged]
  rfl

theorem groverM_lastTagged (n anc : Nat) (p : Option (List Nat)) :
    lastTagged p (groverM n anc) = some (andChainSeed 0 anc []) := by
  rw [groverM, lastTagged_palindrome_mid _ _ p rfl, andChain_firstTagged]
  rfl

theorem groverM_kick_mem (n anc : Nat) : (false, mczKickSup 0 n anc []) ∈ groverM n anc := by
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..))

theorem groverM_ripple (bound n anc : Nat) (hb : anc + (n - 2) < bound) (p : Option (List Nat))
    (hp : ∀ l, p = some l → ∃ w, w ∈ l ∧ w ∈ andChainSeed 0 anc [] ∧ w < bound) :
    Ripple bound p (groverM n anc) := by
  have hb0 : 0 + anc + (n - 2) < bound := by omega
  exact (mcz_ripple_pos bound (andChainSups 0 n anc []) (andChainSeed 0 anc [])
    (mczKickSup 0 n anc []) p (andChain_firstTagged 0 n anc [])
    (andChain_ripple_none bound 0 n anc [] hb0)
    (andChain_lastTagged_mem bound 0 n anc [] hb0 none) hp).1

theorem groverM_ripple_none (bound n anc : Nat) (hb : anc + (n - 2) < bound) :
    Ripple bound none (groverM n anc) :=
  groverM_ripple bound n anc hb none (fun _ hl => absurd hl (by simp))

theorem groverM_ripple_seed (bound n anc : Nat) (hb : anc + (n - 2) < bound) :
    Ripple bound (some (andChainSeed 0 anc [])) (groverM n anc) := by
  refine groverM_ripple bound n anc hb (some (andChainSeed 0 anc [])) ?_
  intro l hl
  obtain rfl : andChainSeed 0 anc [] = l := Option.some_inj.mp hl
  exact ⟨0, List.mem_cons_self .., List.mem_cons_self .., by omega⟩

/-! ### §24.5  ONE `k`-LOOP TRIP. -/

theorem groverEnv_n (n k s anc rec j : Nat) :
    (GExpr.var "n").eval (("t", j) :: groverEnv n k s anc rec) [] = n := rfl

theorem groverEnv_anc (n k s anc rec j : Nat) :
    (GExpr.var "anc").eval (("t", j) :: groverEnv n k s anc rec) [] = anc := rfl

/-- The supports of ONE iteration of the `k`-loop, named. -/
def groverIterSups (n k s anc rec j : Nat) : List (Bool × List Nat) :=
  (opSupports (groverEnv n k s anc rec) [] 0 [] []
    (elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec) groverIterBody)).getD []

/-- ★★★★ **ONE GROVER ITERATION: VALUE, FRONTIERS, THE KICK ENTRY, AND — GIVEN THE BOARD WIDTH —
    THE RIPPLE.**  Mirrors `iter_cost` (§13.7) block for block, at the same fuel offsets, and
    carries the two-environment split the same way: the body elaborates under the loop binder and
    the walk runs at the OUTER environment, reconciled by `opSupports_env_irrel`. -/
theorem grover_iter_block (n k s anc rec j : Nat) (h3 : 3 ≤ n) :
    opSupports (groverEnv n k s anc rec) [] 0 [] []
        (elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec) groverIterBody)
      = some (groverIterSups n k s anc rec j)
    ∧ firstTagged (groverIterSups n k s anc rec j) = some (andChainSeed 0 anc [])
    ∧ lastTagged none (groverIterSups n k s anc rec j) = some (andChainSeed 0 anc [])
    ∧ (false, mczKickSup 0 n anc []) ∈ groverIterSups n k s anc rec j
    ∧ ∀ bound : Nat, anc + (n - 2) < bound →
        Ripple bound none (groverIterSups n k s anc rec j) := by
  have hMo : opSupports (("t", j) :: groverEnv n k s anc rec) [] 0 [] []
      (elabAt groverGenv [] 25 (("t", j) :: groverEnv n k s anc rec)
        (Circ.call "mcz" [GExpr.lit n, GExpr.lit anc] MapExpr.idM))
      = some (groverM n anc) :=
    mcz_supports_pos [] (("t", j) :: groverEnv n k s anc rec) 16 (.lit n) (.lit anc) 0 []
      (andChainSups 0 n anc []) h3
      (fun g => andChain_supports [] (("t", j) :: groverEnv n k s anc rec) g
        (.lit n) (.lit anc) 0 [])
  have hMd : opSupports (("t", j) :: groverEnv n k s anc rec) [] 0 [] []
      (elabAt groverGenv [] 25 (("t", j) :: groverEnv n k s anc rec)
        (Circ.call "mcz" [GExpr.var "n", GExpr.var "anc"] MapExpr.idM))
      = some (groverM n anc) :=
    mcz_supports_pos [] (("t", j) :: groverEnv n k s anc rec) 16 (.var "n") (.var "anc") 0 []
      (andChainSups 0 n anc []) h3
      (fun g => andChain_supports [] (("t", j) :: groverEnv n k s anc rec) g
        (.lit n) (.lit anc) 0 [])
  obtain ⟨A1, B1, hOval, hA1c, hB1c⟩ :=
    groverOracle_supports [] (("t", j) :: groverEnv n k s anc rec) 16 0 []
      (.var "n") (.var "s") (.var "anc") (groverM n anc) hMo
  obtain ⟨A2, B2, hDval, hA2c, hB2c⟩ :=
    groverDiffusion_supports [] (("t", j) :: groverEnv n k s anc rec) 16 0 []
      (groverM n anc) hMd
  have hSE : opSupports (("t", j) :: groverEnv n k s anc rec) [] 0 [] []
      (elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec) groverIterBody)
      = some ((A1 ++ (groverM n anc ++ B1)) ++ (A2 ++ (groverM n anc ++ B2))) := by
    show opSupports (("t", j) :: groverEnv n k s anc rec) [] 0 [] []
      (elabAt groverGenv [] (28 + 1) (("t", j) :: groverEnv n k s anc rec)
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)) = _
    rw [FormalRV.QParam.elab_seq]
    exact opSupports_seq_eq _ [] 0 [] [] _ _ _ _ hOval hDval
  have hground : FormalRV.QParam.isGround
      (elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec) groverIterBody) = true := by
    show FormalRV.QParam.isGround (elabAt groverGenv [] (28 + 1)
      (("t", j) :: groverEnv n k s anc rec)
      (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
        ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)) = true
    rw [FormalRV.QParam.elab_seq]
    simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
    exact ⟨groverOracle_elab_isGround [] (("t", j) :: groverEnv n k s anc rec) 16 _ _ _,
      groverDiffusion_elab_isGround [] (("t", j) :: groverEnv n k s anc rec) 15⟩
  have hS : opSupports (groverEnv n k s anc rec) [] 0 [] []
      (elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec) groverIterBody)
      = some ((A1 ++ (groverM n anc ++ B1)) ++ (A2 ++ (groverM n anc ++ B2))) := by
    rw [opSupports_env_irrel [] (groverEnv n k s anc rec)
      (("t", j) :: groverEnv n k s anc rec) _ hground 0 [] []]
    exact hSE
  have hEq : groverIterSups n k s anc rec j
      = (A1 ++ (groverM n anc ++ B1)) ++ (A2 ++ (groverM n anc ++ B2)) := by
    show (opSupports (groverEnv n k s anc rec) [] 0 [] [] _).getD [] = _
    rw [hS]; rfl
  refine ⟨by rw [hEq]; exact hS, ?_, ?_, ?_, ?_⟩
  · rw [hEq, firstTagged_append, firstTagged_cliff_wrap A1 _ B1 hA1c hB1c,
      groverM_firstTagged]
    rfl
  · rw [hEq, lastTagged_append, lastTagged_cliff_wrap A1 _ B1 none hA1c hB1c,
      groverM_lastTagged, lastTagged_cliff_wrap A2 _ B2 _ hA2c hB2c, groverM_lastTagged]
  · rw [hEq]
    exact List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_left _ (groverM_kick_mem n anc)))
  · intro bound hb
    rw [hEq]
    refine (Ripple_append bound _ _ none).mpr ⟨?_, ?_⟩
    · exact (Ripple_cliff_wrap bound A1 _ B1 none hA1c hB1c).mpr
        (groverM_ripple_none bound n anc hb)
    · rw [lastTagged_cliff_wrap A1 _ B1 none hA1c hB1c, groverM_lastTagged]
      exact (Ripple_cliff_wrap bound A2 _ B2 _ hA2c hB2c).mpr
        (groverM_ripple_seed bound n anc hb)

/-! ### §24.6  THE WHOLE PROGRAM. -/

theorem groverEnv_top_n (n k s anc rec : Nat) :
    (GExpr.var "n").eval (groverEnv n k s anc rec) [] = n := rfl

theorem groverEnv_top_k (n k s anc rec : Nat) :
    (GExpr.var "k").eval (groverEnv n k s anc rec) [] = k := rfl

/-- The `k`-loop's supports: `k` trips, concatenated. -/
def groverKLoopSups (n k s anc rec : Nat) : List (Bool × List Nat) :=
  (List.range k).foldl (fun a j => a ++ groverIterSups n k s anc rec j) []

theorem grover_kLoop_value (n k s anc rec : Nat) (h3 : 3 ≤ n) :
    opSupports (groverEnv n k s anc rec) [] 0 [] []
        (elabAt groverGenv [] 30 (groverEnv n k s anc rec)
          (Circ.forRange "t" (.lit 0) (.var "k") groverIterBody))
      = some (groverKLoopSups n k s anc rec) := by
  show opSupports (groverEnv n k s anc rec) [] 0 [] []
    (elabAt groverGenv [] (29 + 1) (groverEnv n k s anc rec)
      (Circ.forRange "t" (.lit 0) (.var "k") groverIterBody)) = _
  rw [FormalRV.QParam.elab_forRange]
  have h0 : (GExpr.lit 0).eval (groverEnv n k s anc rec) [] = 0 := rfl
  have hk : (GExpr.var "k").eval (groverEnv n k s anc rec) [] = k := rfl
  rw [h0, hk, Nat.sub_zero]
  have hfun : (fun j => elabAt groverGenv [] 29 (("t", 0 + j) :: groverEnv n k s anc rec)
        groverIterBody)
      = (fun j => elabAt groverGenv [] 29 (("t", j) :: groverEnv n k s anc rec)
        groverIterBody) := by
    funext j; rw [Nat.zero_add]
  rw [hfun]
  exact opSupports_unrollAsc (groverEnv n k s anc rec) [] 0 [] [] _
    (groverIterSups n k s anc rec) k (fun j _ => (grover_iter_block n k s anc rec j h3).1)

theorem grover_kLoop_ripple (bound n k s anc rec : Nat) (h3 : 3 ≤ n)
    (hb : anc + (n - 2) < bound) :
    Ripple bound none (groverKLoopSups n k s anc rec) := by
  refine (Ripple_foldl_range bound (groverIterSups n k s anc rec)
    (fun _ q => q = none ∨ q = some (andChainSeed 0 anc [])) none []
    (Ripple_nil bound none) (Or.inl rfl) k ?_).1
  intro j _ q hq
  obtain ⟨-, hf, hl, -, hr⟩ := grover_iter_block n k s anc rec j h3
  refine ⟨?_, Or.inr (lastTagged_none_some _ q _ hl)⟩
  refine Ripple_refront bound _ none q (hr bound hb) ?_
  intro e he l hl'
  obtain rfl : andChainSeed 0 anc [] = e := Option.some_inj.mp (hf.symm.trans he)
  rcases hq with rfl | rfl
  · exact absurd hl' (by simp)
  · obtain rfl : andChainSeed 0 anc [] = l := Option.some_inj.mp hl'
    exact ⟨0, List.mem_cons_self .., List.mem_cons_self .., by omega⟩

/-- ★★★★★ **THE WHOLE PROGRAM'S SUPPORTS LIST** — the opening `H` band, the `k`-loop, the record
    band.  Mirrors `groverProg_cost` (§13.7) block for block, at the same fuel offsets. -/
theorem grover_supports_value (n k s anc rec : Nat) (h3 : 3 ≤ n) :
    ∃ H R, opSupports (groverEnv n k s anc rec) [] 0 [] [] (groverElab n k s anc rec)
        = some (H ++ (groverKLoopSups n k s anc rec ++ R))
      ∧ CliffOnly H ∧ CliffOnly R := by
  obtain ⟨H, hHval, hHc⟩ := hBand_supports [] (groverEnv n k s anc rec) 29 0 [] (.var "n")
  obtain ⟨R, hRval, hRc⟩ :=
    recordBand_supports [] (groverEnv n k s anc rec) 25 0 [] (.var "n")
      ((GExpr.var "rec").add (.var "n"))
  refine ⟨H, R, ?_, hHc, hRc⟩
  show opSupports (groverEnv n k s anc rec) [] 0 [] []
    (elabAt groverGenv [] (30 + 1 + 1) (groverEnv n k s anc rec)
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "t" (.lit 0) (.var "k") groverIterBody
        ⨾ Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))) = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  exact opSupports_seq_eq _ [] 0 [] [] _ _ H _ hHval
    (opSupports_seq_eq _ [] 0 [] [] _ _ _ R (grover_kLoop_value n k s anc rec h3) hRval)

/-! ### §24.7  THE BOARD IS WIDE ENOUGH — the wire-range side condition, DISCHARGED. -/

/-- ★★★ **`anc + (n−2)` IS BELOW THE BOARD** whenever the chain actually exists (`3 ≤ n`,
    `1 ≤ k`).  Proved, not assumed: the `mcz` phase kick reads wire `anc + n − 3`, its support
    entry IS a member of the whole program's supports list, and `opSupports_mem_wires` puts that
    wire in `Circ.wires`, whence `mem_le_foldl_max`.

    ⚠ It is FALSE at `k = 0` — there is no chain in the program then — which is exactly why the
    `k = 0` slice is closed separately (and is content-free). -/
theorem grover_anc_lt_bound (n k s anc rec : Nat) (h3 : 3 ≤ n) (hk : 1 ≤ k) :
    anc + (n - 2)
      < Circ.wireBound (groverEnv n k s anc rec) [] (groverElab n k s anc rec) + 1 := by
  obtain ⟨H, R, hWval, -, -⟩ := grover_supports_value n k s anc rec h3
  obtain ⟨-, -, -, hkick, -⟩ := grover_iter_block n k s anc rec 0 h3
  have hmemK : (false, mczKickSup 0 n anc []) ∈ groverKLoopSups n k s anc rec :=
    mem_foldl_append_of_mem (groverIterSups n k s anc rec) _ (List.range k) [] 0
      (List.mem_range.mpr hk) hkick
  have hmem : (false, mczKickSup 0 n anc [])
      ∈ H ++ (groverKLoopSups n k s anc rec ++ R) :=
    List.mem_append_right _ (List.mem_append_left _ hmemK)
  have hg : FormalRV.QParam.isGround (groverElab n k s anc rec) = true :=
    groverProg_elab_isGround (groverEnv n k s anc rec) 15
  have hle := supports_wire_succ_le_wireBound (groverEnv n k s anc rec) []
    (groverElab n k s anc rec) hg _ hWval _ hmem (0 + (anc + n - 3))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  omega

/-! ### §24.8  ★★★★★ `hrip` — THE HYPOTHESIS OF `groverRdepthFixed_of_ripple`, DISCHARGED. -/

theorem grover_ripple_core (n k s anc rec : Nat) (h3 : 3 ≤ n) (hk : 1 ≤ k) :
    Ripple (Circ.wireBound (groverEnv n k s anc rec) [] (groverElab n k s anc rec) + 1) none
      (supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec)) := by
  obtain ⟨H, R, hWval, hHc, hRc⟩ := grover_supports_value n k s anc rec h3
  have hsup : supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec)
      = H ++ (groverKLoopSups n k s anc rec ++ R) := by
    show (opSupports (groverEnv n k s anc rec) [] 0 [] [] _).getD [] = _
    rw [hWval]; rfl
  rw [hsup]
  exact (Ripple_cliff_wrap _ H _ R none hHc hRc).mpr
    (grover_kLoop_ripple _ n k s anc rec h3 (grover_anc_lt_bound n k s anc rec h3 hk))

/-- ★★★★★ **`hrip` — PROVED, AT ABSTRACT `n`, `k`, `s`, `anc`, `rec`.**

    Three regimes, and only one of them has content:
    * `n = 2` — `mcz`'s compile-time `ite` erases the chain, no Toffoli survives
      (`grover_ripple_at_n_two`);
    * `k = 0` — the loop has no trips, no Toffoli survives (`grover_ripple_at_k_zero`);
    * `3 ≤ n ∧ 1 ≤ k` — the real claim (`grover_ripple_core`).

    ⚠ The first two are discharged FROM THE TOFFOLI COUNT ALONE and therefore constrain no
    schedule; they are stated separately rather than folded in so that the vacuity is visible. -/
theorem grover_hrip : ∀ n k s anc rec : Nat, 2 ≤ n →
    Ripple (Circ.wireBound (groverEnv n k s anc rec) [] (groverElab n k s anc rec) + 1) none
      (supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec)) := by
  intro n k s anc rec hn
  by_cases h3 : 3 ≤ n
  · by_cases hk : 1 ≤ k
    · exact grover_ripple_core n k s anc rec h3 hk
    · obtain rfl : k = 0 := by omega
      exact grover_ripple_at_k_zero n s anc rec hn
  · obtain rfl : n = 2 := by omega
    exact grover_ripple_at_n_two k s anc rec

/-! ### §24.9  ★★★★★ THE OBLIGATION. -/

/-- ★★★★★ **`groverRdepthFixed` — DISCHARGED.**  All three conjuncts, at every parameter point
    with `2 ≤ n`. -/
theorem groverRdepthFixed_holds : groverRdepthFixed := groverRdepthFixed_of_ripple grover_hrip

/-- ★★★★★ **`grover_R_depth` — DISCHARGED.**  The shipped field, verbatim and unweakened:
    Toffoli depth `= 4·k·(n−2)` and `maxLayerWidth ≤ 1`, at every `n ≥ 2`, every `k`, every `s`,
    every ancilla and record base — including the DEGENERATE layouts `groverW` forbids. -/
theorem grover_R_depth_holds : grover_R_depth := by
  intro n k s anc rec hn
  obtain ⟨-, hd, hw⟩ := groverRdepthFixed_holds n k s anc rec hn
  exact ⟨hd, hw⟩

/-- ★ **THE FIELD'S SHAPE, LITERALLY** — `grover_R_depth` unfolded, so that a later edit that
    weakened either conjunct would be a type error here. -/
theorem grover_R_depth_unfolded (n k s anc rec : Nat) (hn : 2 ≤ n) :
    toffoliDepth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) = 4 * k * (n - 2)
      ∧ maxLayerWidth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) ≤ 1 :=
  grover_R_depth_holds n k s anc rec hn

/-! ### §24.10  ★★ THE DEPTH COLUMN, ROUTED ONTO THE CANONICAL WALK.  (2026-08-16)

⚠⚠ **WHAT THIS SECTION DOES AND, JUST AS IMPORTANTLY, WHAT IT CANNOT DO.**

`FormalRV/QParam/DepthOne.lean` establishes ONE depth path and names `Layering.circDepth?` canonical
*because it REFUSES*: `toffoliDepth`, `maxLayerWidth` and `supportsOf` all end in `.getD []`, so on a
program the walk cannot analyse they read `0`, `0` and `[]` — the `supportsof-getd` class.

★ For MeasAdder that is fully repairable, and it is repaired: `measAdder_R_depth_canonical`
(`MeasAdderDepth.lean` §D5) states the depth as `circDepth? … = some (12n − 5)` and the shipped
`ExH.circDepth` equation is derived from it.

⚠ **FOR GROVER IT IS NOT, AND THE REASON IS THE METRIC, NOT AN OVERSIGHT.**  `groverRdepth`'s
number is TOFFOLI depth — Cliffords propagate ready-times but occupy no layer — while `circDepth?`
is the ALL-GATE depth.  They are two READINGS OF ONE WALK (`Layering` §2 versus §5), not two walks,
and `Layering` ships no refusing reading of the Toffoli metric.  Restating `4k(n−2)` on `circDepth?`
would be a FALSE claim about a different number, and defining a refusing Toffoli depth here would
fork the depth layer — exactly what `DepthOne` exists to prevent.

⇒ what is routed here is the part that is common to both readings: THE WALK. `grover_supportsOf_is_the_accepted_walk`
shows the `.getD []` in `toffoliDepth`/`maxLayerWidth` never fires, and `grover_circDepth_canonical`
shows the canonical refusing object accepts this program and computes the ASAP depth of that SAME
list.  No depth number is re-proved and none is added. -/

/-- ★★ **THE `.getD []` NEVER FIRES ON GROVER.**  `supportsOf` is what `toffoliDepth` and
    `maxLayerWidth` fold, and here it IS the walk's value, not the `[]` default — so both shipped
    conjuncts are readings of a walk that succeeded.  Transported from `grover_R_depth_sups`. -/
theorem grover_supportsOf_is_the_accepted_walk (n k s anc rec : Nat) (hn : 2 ≤ n) :
    opSupports (groverEnv n k s anc rec) [] 0 [] [] (groverElab n k s anc rec)
      = some (supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec)) := by
  obtain ⟨sups, h⟩ := grover_R_depth_sups n k s anc rec hn
  show _ = some ((opSupports (groverEnv n k s anc rec) [] 0 [] []
    (groverElab n k s anc rec)).getD [])
  rw [h]
  rfl

/-- ★★ **THE CANONICAL DEPTH OBJECT ACCEPTS GROVER**, and its value is the ASAP depth of the very
    list `toffoliDepth` folds.  ⚠ This is NOT `4k(n−2)`: that is the Toffoli-layer count, this is
    the all-gate depth.  Stating it keeps Grover on `Layering.circDepth?` without inventing a
    number nobody proved. -/
theorem grover_circDepth_canonical (n k s anc rec : Nat) (hn : 2 ≤ n) :
    circDepth? (groverEnv n k s anc rec) [] (groverElab n k s anc rec)
      = some (asapDepth ((supportsOf (groverEnv n k s anc rec) []
          (groverElab n k s anc rec)).map Prod.snd)) := by
  show (opSupports (groverEnv n k s anc rec) [] 0 [] [] (groverElab n k s anc rec)).map _ = _
  rw [grover_supportsOf_is_the_accepted_walk n k s anc rec hn]
  rfl

/-- ★★★ **`grover_R_depth`, WITH ITS WALK.**  The shipped pair, plus the two facts that say the
    pair is about an analysed circuit: the walk accepted (so `supportsOf` is its value) and the
    canonical refusing depth object does not refuse.  `groverRdepthFixed`'s conjunct 1 is the same
    content in `∃`-form; this is the version stated on `Layering.circDepth?`. -/
theorem grover_R_depth_on_the_accepted_walk (n k s anc rec : Nat) (hn : 2 ≤ n) :
    opSupports (groverEnv n k s anc rec) [] 0 [] [] (groverElab n k s anc rec)
        = some (supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec))
      ∧ (circDepth? (groverEnv n k s anc rec) [] (groverElab n k s anc rec)).isSome = true
      ∧ toffoliDepth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) = 4 * k * (n - 2)
      ∧ maxLayerWidth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) ≤ 1 := by
  refine ⟨grover_supportsOf_is_the_accepted_walk n k s anc rec hn, ?_,
    (grover_R_depth_holds n k s anc rec hn).1, (grover_R_depth_holds n k s anc rec hn).2⟩
  rw [grover_circDepth_canonical n k s anc rec hn]
  rfl


end FormalRV.Examples.Grover.Spec

/-! ### THE GATE. -/

#verify_clean FormalRV.Shor.Program.Layering.Serial.mem_foldl_append_acc
#verify_clean FormalRV.Shor.Program.Layering.Serial.mem_foldl_append_of_mem
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_refront
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_repeat
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_repeat_gen
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_unrollAsc
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_foldl_range
#verify_clean FormalRV.Shor.Program.Layering.Serial.lastTagged_of_all_cliff
#verify_clean FormalRV.Examples.Grover.Spec.opSupports_reverse
#verify_clean FormalRV.Examples.Grover.Spec.andChain_supports
#verify_clean FormalRV.Examples.Grover.Spec.andChain_ripple
#verify_clean FormalRV.Examples.Grover.Spec.mcz_supports_pos
#verify_clean FormalRV.Examples.Grover.Spec.mcz_ripple_pos
#verify_clean FormalRV.Examples.Grover.Spec.groverOracle_supports
#verify_clean FormalRV.Examples.Grover.Spec.groverDiffusion_supports
#verify_clean FormalRV.Examples.Grover.Spec.Ripple_cliff_wrap
#verify_clean FormalRV.Examples.Grover.Spec.lastTagged_cliff_wrap
#verify_clean FormalRV.Examples.Grover.Spec.hBand_supports
#verify_clean FormalRV.Examples.Grover.Spec.recordBand_supports
#verify_clean FormalRV.Examples.Grover.Spec.eval_lit_env_irrel
#verify_clean FormalRV.Examples.Grover.Spec.opSupports_env_irrel
#verify_clean FormalRV.Examples.Grover.Spec.opSupports_mem_wires
#verify_clean FormalRV.Examples.Grover.Spec.supports_wire_succ_le_wireBound
#verify_clean FormalRV.Examples.Grover.Spec.firstTagged_of_all_cliff
#verify_clean FormalRV.Examples.Grover.Spec.firstTagged_cliff_wrap
#verify_clean FormalRV.Examples.Grover.Spec.groverM_firstTagged
#verify_clean FormalRV.Examples.Grover.Spec.groverM_lastTagged
#verify_clean FormalRV.Examples.Grover.Spec.groverM_kick_mem
#verify_clean FormalRV.Examples.Grover.Spec.groverM_ripple
#verify_clean FormalRV.Examples.Grover.Spec.groverM_ripple_none
#verify_clean FormalRV.Examples.Grover.Spec.groverM_ripple_seed
#verify_clean FormalRV.Examples.Grover.Spec.groverEnv_n
#verify_clean FormalRV.Examples.Grover.Spec.groverEnv_anc
#verify_clean FormalRV.Examples.Grover.Spec.grover_iter_block
#verify_clean FormalRV.Examples.Grover.Spec.groverEnv_top_n
#verify_clean FormalRV.Examples.Grover.Spec.groverEnv_top_k
#verify_clean FormalRV.Examples.Grover.Spec.grover_kLoop_value
#verify_clean FormalRV.Examples.Grover.Spec.grover_kLoop_ripple
#verify_clean FormalRV.Examples.Grover.Spec.grover_supports_value
#verify_clean FormalRV.Examples.Grover.Spec.grover_anc_lt_bound
#verify_clean FormalRV.Examples.Grover.Spec.grover_ripple_core
#verify_clean FormalRV.Examples.Grover.Spec.grover_hrip
#verify_clean FormalRV.Examples.Grover.Spec.groverRdepthFixed_holds
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_holds
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_unfolded
#verify_clean FormalRV.Examples.Grover.Spec.grover_supportsOf_is_the_accepted_walk
#verify_clean FormalRV.Examples.Grover.Spec.grover_circDepth_canonical
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_on_the_accepted_walk


