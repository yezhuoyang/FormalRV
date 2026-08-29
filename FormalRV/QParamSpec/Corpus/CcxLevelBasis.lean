/-
  FormalRV.QParamSpec.Corpus.CcxLevelBasis — ★★★★★ **ONE `for` LOOP OF `CCX`s, AT AN ARBITRARY
  STATE.**

      for lo ≤ r < hi:  CCX(ca + cs*r, da + ds*r, ta + ts*r)

  ⚠⚠ **WHY THIS IS NOT `QclaBands.ccxBand_fold_eq`.**  That lemma computes the loop's result as a
  `writeBits`-VALUE, and to do so it must assume the state is exactly three freshly written,
  pairwise disjoint bands.  That is true of `qclaInitG`, which runs once on a clean register.  It
  is FALSE of a tree: `qclaCarry`'s levels read each other's outputs, so by level two the state is
  no longer any triple of fresh bands and the value form cannot even be stated.

  ★ So this module says less and applies everywhere: at an ARBITRARY `f`, a level

    - writes `f t ⊕ (f c₁ && f c₂)` at each of its own targets  (`ccxLevel_at`), and
    - changes nothing else                                     (`ccxLevel_off`).

  Composing levels is then just composing these two facts, and the ARITHMETIC of what gets computed
  lives entirely in `Corpus.CarryTreeBasis`, where it belongs.

  ⚠ THE DISJOINTNESS IS BOUNDED BY THE TRIP COUNT (`i < m`, `j < m`) and not global.  A level's
  controls may sit in the SAME band as its targets — in `qclaPLevel` they do, one block lower — so
  an unbounded hypothesis would be unmeetable by the very circuit this is for.

  ★ HOME: the `Gate`/`ascGate` rail (`Rail` §12b), so a `.prog` loop reaches it through
  `toBaseCom_unrollAsc_gate` and nothing here re-derives a lowering.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusCcxLevel

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open Matrix FormalRV.BQAlgo

/-! ## §1 THE CELL -/

/-- the level's `r`-th gate: one `CCX` whose three wires are AFFINE in `r`.

★ Every `CCX` loop in `80_CainXu2026.prog`'s carry tree has this shape, including the ones whose
controls are themselves ancilla written by an earlier level — the affine map is on the WIRE INDEX,
and says nothing about what the wire holds. -/
def ccxCell (ca cs da ds ta ts : Nat) (k : Nat) : Gate :=
  Gate.CCX (ca + cs * k) (da + ds * k) (ta + ts * k)

/-- the level itself, on the canonical ascending-tree rail. -/
def ccxLevel (ca cs da ds ta ts : Nat) (m : Nat) : Gate :=
  ascGate (ccxCell ca cs da ds ta ts) m

theorem ccxLevel_zero (ca cs da ds ta ts : Nat) :
    ccxLevel ca cs da ds ta ts 0 = Gate.I := rfl

theorem ccxLevel_succ (ca cs da ds ta ts m : Nat) :
    ccxLevel ca cs da ds ta ts (m + 1)
      = Gate.seq (ccxLevel ca cs da ds ta ts m) (ccxCell ca cs da ds ta ts m) := rfl

/-! ## §2 WHAT A LEVEL LEAVES ALONE -/

/-- ★★★★★ **OFF THE TARGET BAND, NOTHING MOVES.**  ⚠ No disjointness is needed here at all: the
only wires a `CCX` writes are its targets, so a wire that is not one of THEM survives whatever the
controls are doing. -/
theorem ccxLevel_off (ca cs da ds ta ts : Nat) (f : BasisFn) (w : Nat) :
    ∀ m, (∀ k, k < m → w ≠ ta + ts * k) →
      Gate.applyNat (ccxLevel ca cs da ds ta ts m) f w = f w := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ M ih =>
      intro hw
      rw [ccxLevel_succ]
      show update (Gate.applyNat (ccxLevel ca cs da ds ta ts M) f) (ta + ts * M) _ w = _
      rw [update_neq _ _ _ _ (hw M (by omega)), ih (fun k hk => hw k (by omega))]

/-! ## §3 WHAT A LEVEL WRITES -/

/-- ★★★★★★ **AT ITS OWN TARGET, A LEVEL WRITES `t ⊕ (c₁ && c₂)` — READ FROM THE INPUT STATE.**

⚠⚠ THE TWO CONTROL HYPOTHESES ARE THE WHOLE CONTENT.  Without them a control could be one of this
level's own targets, the loop would read a value it had just written, and the level would compute
something that is not a function of `f` at all.  `qclaPLevel` at `s ≥ 2` reads the ancilla block
level `s−1` wrote — a DIFFERENT block of the same band — so these are real, checkable obligations
about the layout and not bookkeeping. -/
theorem ccxLevel_at (ca cs da ds ta ts : Nat) (hts : 0 < ts) (f : BasisFn) :
    ∀ m, (∀ i, i < m → ∀ j, j < m → ca + cs * i ≠ ta + ts * j) →
         (∀ i, i < m → ∀ j, j < m → da + ds * i ≠ ta + ts * j) →
      ∀ i, i < m →
        Gate.applyNat (ccxLevel ca cs da ds ta ts m) f (ta + ts * i)
          = xor (f (ta + ts * i)) (f (ca + cs * i) && f (da + ds * i)) := by
  intro m
  induction m with
  | zero => intro _ _ i hi; omega
  | succ M ih =>
      intro hct hdt i hi
      rw [ccxLevel_succ]
      show update (Gate.applyNat (ccxLevel ca cs da ds ta ts M) f) (ta + ts * M) _ _ = _
      by_cases hiM : i = M
      · -- ★ the cell just written: both controls are read THROUGH the earlier cells, and §2 says
        --   they came through unchanged.
        subst hiM
        rw [update_eq,
          ccxLevel_off ca cs da ds ta ts f (ca + cs * i) i
            (fun k hk => hct i (by omega) k (by omega)),
          ccxLevel_off ca cs da ds ta ts f (da + ds * i) i
            (fun k hk => hdt i (by omega) k (by omega)),
          ccxLevel_off ca cs da ds ta ts f (ta + ts * i) i
            (fun k hk => by
              intro he
              have : i = k := Nat.eq_of_mul_eq_mul_left hts (by omega)
              omega)]
      · have hne : ta + ts * i ≠ ta + ts * M := by
          intro he; exact hiM (Nat.eq_of_mul_eq_mul_left hts (by omega))
        rw [update_neq _ _ _ _ hne,
          ih (fun a ha b hb => hct a (by omega) b (by omega))
             (fun a ha b hb => hdt a (by omega) b (by omega)) i (by omega)]

/-! ## §3b A LEVEL IS AN INVOLUTION -/

/-- ★★★★★★ **RUNNING A LEVEL TWICE IS RUNNING IT NOT AT ALL.**  Each `CCX` is self-inverse, and
the two control hypotheses are what make the SECOND run read the SAME controls as the first — a
level whose controls sat on its own targets would not be an involution at all.

⚠ This is the `applyNat`-level statement, not a `Gate` equality: the tree composed with itself is
a different TERM from `Gate.I`, and only its ACTION is the identity. -/
theorem ccxLevel_involutive (ca cs da ds ta ts : Nat) (hts : 0 < ts) (m : Nat)
    (hct : ∀ i, i < m → ∀ j, j < m → ca + cs * i ≠ ta + ts * j)
    (hdt : ∀ i, i < m → ∀ j, j < m → da + ds * i ≠ ta + ts * j)
    (f : BasisFn) :
    Gate.applyNat (ccxLevel ca cs da ds ta ts m)
        (Gate.applyNat (ccxLevel ca cs da ds ta ts m) f) = f := by
  funext w
  by_cases hw : ∃ i, i < m ∧ w = ta + ts * i
  · obtain ⟨i, hi, rfl⟩ := hw
    rw [ccxLevel_at ca cs da ds ta ts hts
        (Gate.applyNat (ccxLevel ca cs da ds ta ts m) f) m hct hdt i hi,
      ccxLevel_at ca cs da ds ta ts hts f m hct hdt i hi,
      ccxLevel_off ca cs da ds ta ts f (ca + cs * i) m (fun k hk => hct i hi k hk),
      ccxLevel_off ca cs da ds ta ts f (da + ds * i) m (fun k hk => hdt i hi k hk)]
    cases f (ta + ts * i) <;> cases f (ca + cs * i) <;> cases f (da + ds * i) <;> rfl
  · simp only [not_exists, not_and] at hw
    rw [ccxLevel_off ca cs da ds ta ts _ w m (fun k hk => hw k hk),
      ccxLevel_off ca cs da ds ta ts f w m (fun k hk => hw k hk)]

/-- ⚠ ANTI-VACUITY: the level really is not the identity to begin with, so §3b is saying something.
    (`§6`'s witness shows the same level flipping a target; here it comes back.) -/
theorem ccxLevel_involutive_is_satisfiable :
    Gate.applyNat (ccxLevel 0 1 3 1 6 1 3)
        (Gate.applyNat (ccxLevel 0 1 3 1 6 1 3) (fun _ => true)) (6 + 1 * 1) = true := by
  rw [ccxLevel_involutive 0 1 3 1 6 1 (by omega) 3
    (fun i _ j _ => by omega) (fun i _ j _ => by omega) (fun _ => true)]

/-- ★★★★★★ **A LEVEL READS ONLY ITS OWN WIRES.**  Two states that agree on this level's controls,
and at the wire being asked about, agree there afterwards.

⚠ This is the FRAME a compute/uncompute pair needs across an intervening stage: the uncompute's
input is not the forward pass's output, only something that AGREES with it on the bands this level
touches.  `ccxLevel_involutive` alone cannot bridge that. -/
theorem ccxLevel_frame (ca cs da ds ta ts : Nat) (hts : 0 < ts) (m : Nat)
    (hct : ∀ i, i < m → ∀ j, j < m → ca + cs * i ≠ ta + ts * j)
    (hdt : ∀ i, i < m → ∀ j, j < m → da + ds * i ≠ ta + ts * j)
    (f g : BasisFn)
    (hc : ∀ i, i < m → f (ca + cs * i) = g (ca + cs * i))
    (hd : ∀ i, i < m → f (da + ds * i) = g (da + ds * i))
    (w : Nat) (hw : f w = g w) :
    Gate.applyNat (ccxLevel ca cs da ds ta ts m) f w
      = Gate.applyNat (ccxLevel ca cs da ds ta ts m) g w := by
  by_cases hcase : ∃ i, i < m ∧ w = ta + ts * i
  · obtain ⟨i, hi, rfl⟩ := hcase
    rw [ccxLevel_at ca cs da ds ta ts hts f m hct hdt i hi,
      ccxLevel_at ca cs da ds ta ts hts g m hct hdt i hi, hc i hi, hd i hi, hw]
  · simp only [not_exists, not_and] at hcase
    rw [ccxLevel_off ca cs da ds ta ts f w m (fun k hk => hcase k hk),
      ccxLevel_off ca cs da ds ta ts g w m (fun k hk => hcase k hk), hw]

/-! ## §4 WELL-TYPEDNESS -/

/-- ⚠ `Gate.WellTyped` for a `CCX` wants THREE bounds and THREE distinctness facts, and the row has
to supply all six.  ★ The `ca ≠ da` clause is the one a layout argument forgets: two CONTROLS may
not alias either, or the gate is not a `CCX`. -/
theorem ccxLevel_wellTyped (dim ca cs da ds ta ts : Nat) (h0 : 0 < dim) :
    ∀ m, (∀ k, k < m → ca + cs * k < dim ∧ da + ds * k < dim ∧ ta + ts * k < dim
            ∧ ca + cs * k ≠ da + ds * k ∧ ca + cs * k ≠ ta + ts * k
            ∧ da + ds * k ≠ ta + ts * k) →
      Gate.WellTyped dim (ccxLevel ca cs da ds ta ts m) :=
  ascGate_wellTyped (ccxCell ca cs da ds ta ts) h0

/-! ## §5 THE LOWERING -/

/-- ★★★★★ **A `.prog` `for` LOOP OF `CCX`s LOWERS TO `ccxLevel`** — the cell's own lowering is the
only thing that names the three affine wire maps. -/
theorem toBaseCom_ccxLevel {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (ca cs da ds ta ts : Nat)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off
      = some (gateCom dim (ccxCell ca cs da ds ta ts k))) :
    ∀ n, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off
        = some (gateCom dim (ccxLevel ca cs da ds ta ts n)) :=
  toBaseCom_unrollAsc_gate aenv env off g (ccxCell ca cs da ds ta ts) hg

/-! ## §6 ⚠ ANTI-VACUITY -/

/-- ⚠⚠ §3 COMPUTES, AND IT IS NOT THE IDENTITY.  Three cells at stride one over the all-ones
state flip every target.  ★ All nine wires sit in ONE contiguous band `[0, 9)` — controls `0..2`
and `3..5`, targets `6..8` — so what separates them is the BOUNDED index range and nothing else.
That is exactly `qclaPLevel`'s situation, and the reason §3's hypotheses are bounded rather than
global. -/
theorem ccxLevel_at_is_satisfiable :
    Gate.applyNat (ccxLevel 0 1 3 1 6 1 3) (fun _ => true) (6 + 1 * 1) = false := by
  rw [ccxLevel_at 0 1 3 1 6 1 (by omega) (fun _ => true) 3
    (fun i _ j _ => by omega) (fun i _ j _ => by omega) 1 (by omega)]
  decide

/-- ⚠ …and §2 really is a NON-trivial restriction: the same level leaves wire `0` alone. -/
theorem ccxLevel_off_is_satisfiable :
    Gate.applyNat (ccxLevel 0 1 3 1 6 1 3) (fun _ => true) 0 = true :=
  ccxLevel_off 0 1 3 1 6 1 (fun _ => true) 0 3 (fun k hk => by omega)

/-! ## §7 THE **CX** LEVEL — the same five facts, one control fewer

      for lo ≤ r < hi:  CX(ca + cs*r, ta + ts*r)

★ `80_CainXu2026.prog`'s `qclaInitP` and `qclaNotB`, `50_Shor.prog`'s cascades, and every
`B[i] ⊕= A[i]` loop in the corpus have this shape.  ⚠ It is NOT `ccxLevel` with a control tied to
`true`: a `Gate.CX` is a different constructor with a different `WellTyped` (three conditions, not
six), and `Gate.applyNat` matches on it separately. -/

def cxCell (ca cs ta ts : Nat) (k : Nat) : Gate :=
  Gate.CX (ca + cs * k) (ta + ts * k)

def cxLevel (ca cs ta ts : Nat) (m : Nat) : Gate := ascGate (cxCell ca cs ta ts) m

theorem cxLevel_succ (ca cs ta ts m : Nat) :
    cxLevel ca cs ta ts (m + 1)
      = Gate.seq (cxLevel ca cs ta ts m) (cxCell ca cs ta ts m) := rfl

theorem cxLevel_off (ca cs ta ts : Nat) (f : BasisFn) (w : Nat) :
    ∀ m, (∀ k, k < m → w ≠ ta + ts * k) →
      Gate.applyNat (cxLevel ca cs ta ts m) f w = f w := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ M ih =>
      intro hw
      rw [cxLevel_succ]
      show update (Gate.applyNat (cxLevel ca cs ta ts M) f) (ta + ts * M) _ w = _
      rw [update_neq _ _ _ _ (hw M (by omega)), ih (fun k hk => hw k (by omega))]

theorem cxLevel_at (ca cs ta ts : Nat) (hts : 0 < ts) (f : BasisFn) :
    ∀ m, (∀ i, i < m → ∀ j, j < m → ca + cs * i ≠ ta + ts * j) →
      ∀ i, i < m →
        Gate.applyNat (cxLevel ca cs ta ts m) f (ta + ts * i)
          = xor (f (ta + ts * i)) (f (ca + cs * i)) := by
  intro m
  induction m with
  | zero => intro _ i hi; omega
  | succ M ih =>
      intro hct i hi
      rw [cxLevel_succ]
      show update (Gate.applyNat (cxLevel ca cs ta ts M) f) (ta + ts * M) _ _ = _
      by_cases hiM : i = M
      · subst hiM
        rw [update_eq,
          cxLevel_off ca cs ta ts f (ca + cs * i) i
            (fun k hk => hct i (by omega) k (by omega)),
          cxLevel_off ca cs ta ts f (ta + ts * i) i
            (fun k hk => by
              intro he
              have : i = k := Nat.eq_of_mul_eq_mul_left hts (by omega)
              omega)]
      · have hne : ta + ts * i ≠ ta + ts * M := by
          intro he; exact hiM (Nat.eq_of_mul_eq_mul_left hts (by omega))
        rw [update_neq _ _ _ _ hne,
          ih (fun a ha b hb => hct a (by omega) b (by omega)) i (by omega)]

theorem cxLevel_involutive (ca cs ta ts : Nat) (hts : 0 < ts) (m : Nat)
    (hct : ∀ i, i < m → ∀ j, j < m → ca + cs * i ≠ ta + ts * j) (f : BasisFn) :
    Gate.applyNat (cxLevel ca cs ta ts m) (Gate.applyNat (cxLevel ca cs ta ts m) f) = f := by
  funext w
  by_cases hw : ∃ i, i < m ∧ w = ta + ts * i
  · obtain ⟨i, hi, rfl⟩ := hw
    rw [cxLevel_at ca cs ta ts hts (Gate.applyNat (cxLevel ca cs ta ts m) f) m hct i hi,
      cxLevel_at ca cs ta ts hts f m hct i hi,
      cxLevel_off ca cs ta ts f (ca + cs * i) m (fun k hk => hct i hi k hk)]
    cases f (ta + ts * i) <;> cases f (ca + cs * i) <;> rfl
  · simp only [not_exists, not_and] at hw
    rw [cxLevel_off ca cs ta ts _ w m (fun k hk => hw k hk),
      cxLevel_off ca cs ta ts f w m (fun k hk => hw k hk)]

theorem cxLevel_frame (ca cs ta ts : Nat) (hts : 0 < ts) (m : Nat)
    (hct : ∀ i, i < m → ∀ j, j < m → ca + cs * i ≠ ta + ts * j) (f g : BasisFn)
    (hc : ∀ i, i < m → f (ca + cs * i) = g (ca + cs * i))
    (w : Nat) (hw : f w = g w) :
    Gate.applyNat (cxLevel ca cs ta ts m) f w = Gate.applyNat (cxLevel ca cs ta ts m) g w := by
  by_cases hcase : ∃ i, i < m ∧ w = ta + ts * i
  · obtain ⟨i, hi, rfl⟩ := hcase
    rw [cxLevel_at ca cs ta ts hts f m hct i hi, cxLevel_at ca cs ta ts hts g m hct i hi,
      hc i hi, hw]
  · simp only [not_exists, not_and] at hcase
    rw [cxLevel_off ca cs ta ts f w m (fun k hk => hcase k hk),
      cxLevel_off ca cs ta ts g w m (fun k hk => hcase k hk), hw]

/-- ⚠ THREE conditions, not six: a `CX` has one control. -/
theorem cxLevel_wellTyped (dim ca cs ta ts : Nat) (h0 : 0 < dim) :
    ∀ m, (∀ k, k < m → ca + cs * k < dim ∧ ta + ts * k < dim ∧ ca + cs * k ≠ ta + ts * k) →
      Gate.WellTyped dim (cxLevel ca cs ta ts m) :=
  ascGate_wellTyped (cxCell ca cs ta ts) h0

theorem toBaseCom_cxLevel {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (ca cs ta ts : Nat)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (gateCom dim (cxCell ca cs ta ts k))) :
    ∀ n, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off
        = some (gateCom dim (cxLevel ca cs ta ts n)) :=
  toBaseCom_unrollAsc_gate aenv env off g (cxCell ca cs ta ts) hg

/-- ⚠⚠ ANTI-VACUITY: the CX level really is not the identity, and `§7`'s `_at` computes it. -/
theorem cxLevel_at_is_satisfiable :
    Gate.applyNat (cxLevel 0 1 3 1 3) (fun w => decide (w < 3)) (3 + 1 * 0) = true := by
  rw [cxLevel_at 0 1 3 1 (by omega) _ 3 (fun i _ j _ => by omega) 0 (by omega)]
  decide


/-! ## §8 THE **X** LEVEL — the same facts with NO control at all

      for lo ≤ r < hi:  X(ta + ts*r)

★ `80_CainXu2026.prog`'s `qclaNotB`, and every unconditional complement loop in the corpus.
⚠ IT IS NOT `cxLevel` WITH A CONTROL TIED TO `true` — `Gate.X` is its own constructor with its own
`WellTyped` (one condition) and its own `applyNat` arm.  ★ AND IT IS THE ONLY LEVEL WITH NO
CROSS-INDEX HYPOTHESIS: with no control there is nothing for a target to collide WITH, so
`xLevel_at` needs only that the stride is positive. -/

def xCell (ta ts : Nat) (k : Nat) : Gate := Gate.X (ta + ts * k)

def xLevel (ta ts : Nat) (m : Nat) : Gate := ascGate (xCell ta ts) m

theorem xLevel_succ (ta ts m : Nat) :
    xLevel ta ts (m + 1) = Gate.seq (xLevel ta ts m) (xCell ta ts m) := rfl

theorem xLevel_off (ta ts : Nat) (f : BasisFn) (w : Nat) :
    ∀ m, (∀ k, k < m → w ≠ ta + ts * k) →
      Gate.applyNat (xLevel ta ts m) f w = f w := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ M ih =>
      intro hw
      rw [xLevel_succ]
      show update (Gate.applyNat (xLevel ta ts M) f) (ta + ts * M) _ w = _
      rw [update_neq _ _ _ _ (hw M (by omega)), ih (fun k hk => hw k (by omega))]

theorem xLevel_at (ta ts : Nat) (hts : 0 < ts) (f : BasisFn) :
    ∀ m, ∀ i, i < m →
      Gate.applyNat (xLevel ta ts m) f (ta + ts * i) = !(f (ta + ts * i)) := by
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ M ih =>
      intro i hi
      rw [xLevel_succ]
      show update (Gate.applyNat (xLevel ta ts M) f) (ta + ts * M) _ _ = _
      by_cases hiM : i = M
      · subst hiM
        rw [update_eq,
          xLevel_off ta ts f (ta + ts * i) i
            (fun k hk => by
              intro he
              have : i = k := Nat.eq_of_mul_eq_mul_left hts (by omega)
              omega)]
      · have hne : ta + ts * i ≠ ta + ts * M := by
          intro he; exact hiM (Nat.eq_of_mul_eq_mul_left hts (by omega))
        rw [update_neq _ _ _ _ hne, ih i (by omega)]

theorem xLevel_involutive (ta ts : Nat) (hts : 0 < ts) (m : Nat) (f : BasisFn) :
    Gate.applyNat (xLevel ta ts m) (Gate.applyNat (xLevel ta ts m) f) = f := by
  funext w
  by_cases hw : ∃ i, i < m ∧ w = ta + ts * i
  · obtain ⟨i, hi, rfl⟩ := hw
    rw [xLevel_at ta ts hts (Gate.applyNat (xLevel ta ts m) f) m i hi,
      xLevel_at ta ts hts f m i hi]
    cases f (ta + ts * i) <;> rfl
  · simp only [not_exists, not_and] at hw
    rw [xLevel_off ta ts _ w m (fun k hk => hw k hk),
      xLevel_off ta ts f w m (fun k hk => hw k hk)]

theorem toBaseCom_xLevel {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (ta ts : Nat)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (gateCom dim (xCell ta ts k))) :
    ∀ n, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off
        = some (gateCom dim (xLevel ta ts n)) :=
  toBaseCom_unrollAsc_gate aenv env off g (xCell ta ts) hg

theorem xLevel_wellTyped (dim ta ts : Nat) (h0 : 0 < dim) (m : Nat)
    (hfit : ∀ k, k < m → ta + ts * k < dim) :
    Gate.WellTyped dim (xLevel ta ts m) :=
  ascGate_wellTyped (xCell ta ts) h0 m (fun k hk => hfit k hk)

/-- ⚠⚠ ANTI-VACUITY: the level really FLIPS, and only inside its own range. -/
theorem xLevel_is_not_the_identity :
    Gate.applyNat (xLevel 0 2 3) (fun _ => false) 4 = true
      ∧ Gate.applyNat (xLevel 0 2 3) (fun _ => false) 6 = false := by
  refine ⟨?_, ?_⟩
  · rw [show (4 : Nat) = 0 + 2 * 2 from by omega, xLevel_at 0 2 (by omega) _ 3 2 (by omega)]
    rfl
  · rw [xLevel_off 0 2 _ 6 3 (fun k hk => by omega)]

end FormalRV.QParamSpec.CorpusCcxLevel

-- reparse-2026-08-29
