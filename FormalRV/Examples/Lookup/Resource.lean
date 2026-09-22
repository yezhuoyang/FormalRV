/-
  FormalRV.Examples.Lookup.Resource — **THE `R` COUNT COLUMN OF `FormalRV/QParamSpec/Lookup.lean`, ∀ `d`.**

  ## What lands here

  `lookup_R_count_holds : ∀ d tbl, lookup_R_count d tbl` — the `R_holds` field of
  `LookupObligations`, at EVERY address width, EVERY table, EVERY word width and EVERY layout.
  With it, `lookupSpec_fourSlotsFilled` becomes `lookupSpec_fiveSlotsFilled` (§6).

  ## ⚠ WHY THIS COULD NOT BE `rfl`, AND WHY THAT IS THE WHOLE DIFFICULTY

  DJ's, Grover's and MeasAdder's `R_holds` all open with a `rfl`:
  `Circ.costSym (Circ.pevalAt …) = some ce` for ONE literal `ce`, because those three programs call
  NON-RECURSIVE gadgets, so `Circ.pevalAt` reaches its fixpoint in a bounded number of passes
  whatever the parameters are.  **Lookup is the one lane where that is false.**
  `unaryQROMSegCoh` recurses on `d`, and `FormalRV/QParamSpec/Lookup.lean` §6 puts `d` in `rknown`
  precisely so `Circ.peval1` can FOLD the recursion guard — which means the partially evaluated
  term is a TREE OF DEPTH `d` whose `CostExpr` has `2^d` leaves.  At symbolic `d` there is no
  literal `ce` to write down and the kernel cannot reduce anything.

  ⇒ `Lookup.lean` §11 residual (a) records the consequence as *"`lookupSpec` is a FAMILY indexed by
  `(d, tbl)`; ∀-parametricity in `d` is recovered by quantifying over the family"*, and §10 states
  that quantified reading as `lookup_R_count_at_every_d`.  **This file proves it**
  (`lookup_R_count_at_every_d_holds`), so the family reading is no longer a hypothesis.

  ## The three pieces, and why each exists

  1. **`Reach` / `ConvC` (§2) — a convergence algebra for `Circ.pevalAt`.**
     `Circ.pevalAt` is a WHOLE-TREE fixpoint loop (`GateLang.lean:958`), not a per-call fuel: it
     runs `Circ.peval1` over the entire term and STOPS EARLY the moment no `.call` remains.  So it
     does NOT distribute over `⨾`: `pevalAt f (A ⨾ B) = pevalAt f A ⨾ pevalAt f B` is FALSE in
     general, because the early stop freezes a call-free side while the other side keeps folding.
     `Reach n c z` carries exactly the missing hypothesis — *`z` is a `peval1` FIXPOINT and every
     fuel `≥ n` takes `c` to `z`* — and `Reach.seq` is then true and provable.  `ConvC` puts the
     `CostExpr` on top, existentially quantified over `z`, so the induction never has to NAME the
     expanded circuit.
     ⚠ `Reach.pred` is the load-bearing lemma; its `hasCall c = false` branch is where the fixpoint
     hypothesis is actually spent.

  2. **`seg_ConvC` (§3) — the induction on the `unaryQROMSegCoh` recursion, on the `R` rail.**
     The sibling of `FormalRV/QParamSpec/LookupStructure.lean`'s `segCall_OKb`, which runs the same
     induction on the `elabAt` rail for the SYNTACTIC guards.  Same `∀ e` extra-fuel
     generalisation, and the same 12 argument EXPRESSIONS — not literals.  `Circ.peval1`
     substitutes expressions, which is exactly why the shipped `CostExpr` still contains
     `.var "d"` inside its table indices (`Lookup.lean` §6's `rknown_must_carry_d`).
     ⚠ `segBodyE` is pinned to the frozen gadget by `segCohE_defines` (`rfl`), exactly as
     `segCoh_defines` pins `segBody`: a drift in `GidneyPrograms.unaryQROMSegCoh` is a build error,
     not a silent lookalike.

  3. **`segCE_eval` (§4) — the value.**  ONE `CostExpr`, evaluated at an ABSTRACT word width and an
     ABSTRACT layout.  Two fold lemmas are IMPORTED, not re-derived: `FormalRV.Examples.DJ.Spec.foldl_guard_cost` (the
     leaf's masked fold — the lemma Grover's `xMaskCE_eval` uses) and `FormalRV.Examples.DJ.Spec.cost_add_eq`.
     `filter_rev_len` is the one new arithmetic fact, and it is about the PROGRAM rather than the
     counter: the leaf loop reads bit `W-1-j`, so its `filter` runs over the REVERSED window, and
     the count is unchanged only because `(List.range n).map (n-1-·) = (List.range n).reverse`
     (`range_map_rev`).

  ⚠ **NOTHING HERE MENTIONS `BaseCom`, `c_eval`, `pureOf` OR A MATRIX.**  `R` stays the independent
  column `SPEC_NORM.md` §5 requires and `Lookup.lean` §6's header claims.

  ## ⚠ WHAT IS *NOT* HERE, AND WHY

  `lookupRdepth` (`R_depth_holds`) is NOT discharged, and it is a different kind of problem.
  `Lookup.lean` §6 already records that this field goes through `elabAt`, not `pevalAt`; the
  consequence is that its object is a GROUND circuit whose leaf loop has been unrolled `W` times,
  and `Layering.layerWidths` runs an ASAP scheduler over an `Array Nat` of size
  `Circ.wireBound + 1`, writing at wire indices that are ∀-quantified here (`addrBase`, `ancBase`,
  `posBase`, `posStride`, `ctrl`).  A proof must therefore simulate `Array.modify` at SYMBOLIC
  indices through a `2^d`-node tree — a state-machine induction, not a fold, and nothing in this
  file's algebra reaches it.  Stated as the blocker rather than attempted.

  ⚠ And discharging `R` does not make Lookup close: `hS` is UNPROVED at every point.
  ⚠⚠ This paragraph read *"`hS` is PROVED uninhabited at `(d, tbl) = (1, demoTbl)`
  (`LookupStructure.lookupS_holds_is_refuted_at_demoTbl`)"* until 2026-08-20, and it was correct of
  the `lookupS`-shaped hypothesis this file used to take.  The `S` obligation is now
  `lookupS_recorded` (`Lookup.lean` §4-bis) — CORRECT AND OPEN, where it was FALSE — so that
  refutation no longer bites here.  §6 below says so at the slot-pin.

  No `sorry`, no `axiom`, no `decide`, no `native_decide`.
-/
import FormalRV.Examples.Lookup.Structure
import FormalRV.Examples.DJ.GadgetSpec
namespace FormalRV.Examples.Lookup.Spec
open FormalRV.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-! ## §1. THE GADGET BODY AT SYMBOLIC ARGUMENTS — pinned to the frozen gadget -/

def segLeafE (a1 a4 a5 a6 a7 a8 a9 a10 : GExpr) : Circ :=
  Circ.forRange "j" (.lit 0) a1
    (Circ.ite (GPred.testBit (.idx "T" (.add a10 a9))
                 (.sub (.sub a1 (.lit 1)) (.var "j")))
      (Circ.CX a8
        (.add (.add a4 (.mul a7 (.div (.sub (.sub a1 (.lit 1)) (.var "j")) a6)))
              (.mul a5 (.mod (.sub (.sub a1 (.lit 1)) (.var "j")) a6))))
      Circ.skip)

def segNodeE (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr) : Circ :=
  Circ.CCX a8 (.add a2 (.sub a0 (.lit 1))) (.add a3 (.sub a0 (.lit 1)))
  ⨾ Circ.call "unaryQROMSegCoh"
      [.sub a0 (.lit 1), a1, a2, a3, a4, a5, a6, a7,
       .add a3 (.sub a0 (.lit 1)),
       .add a9 (.pow (.lit 2) (.sub a0 (.lit 1))), a10, a11] MapExpr.idM
  ⨾ Circ.CX a8 (.add a3 (.sub a0 (.lit 1)))
  ⨾ Circ.call "unaryQROMSegCoh"
      [.sub a0 (.lit 1), a1, a2, a3, a4, a5, a6, a7,
       .add a3 (.sub a0 (.lit 1)), a9, a10,
       .sub (.add a11 (.pow (.lit 2) (.sub a0 (.lit 1)))) (.lit 1)] MapExpr.idM
  ⨾ Circ.CX a8 (.add a3 (.sub a0 (.lit 1)))
  ⨾ Circ.H (.add a3 (.sub a0 (.lit 1)))
  ⨾ Circ.measure (.add a3 (.sub a0 (.lit 1))) (.sub (.add a11 (.pow (.lit 2) a0)) (.lit 2))
  ⨾ Circ.cif (.sub (.add a11 (.pow (.lit 2) a0)) (.lit 2))
      ((Circ.H (.add a2 (.sub a0 (.lit 1)))
        ⨾ Circ.CX a8 (.add a2 (.sub a0 (.lit 1)))
        ⨾ Circ.H (.add a2 (.sub a0 (.lit 1))))
       ⨾ Circ.X (.add a3 (.sub a0 (.lit 1))))

def segBodyE (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr) : Circ :=
  Circ.ite (GPred.nonzero a0) (segNodeE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
    (segLeafE a1 a4 a5 a6 a7 a8 a9 a10)

theorem segCohE_defines (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr) :
    ∃ g : GadgetDef, lookupGenv.find "unaryQROMSegCoh" = some g
      ∧ g.body.substE (g.params.zip [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11])
        = segBodyE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 :=
  ⟨_, rfl, rfl⟩


/-! ## §2. THE CONVERGENCE ALGEBRA FOR `Circ.pevalAt` -/

section Conv
variable (aenv : ArrEnv) (known : VarEnv)

/-- `Reach n c z` — running `Circ.pevalAt` on `c` with ANY fuel `≥ n` reaches `z`, and `z` is a
`Circ.peval1` FIXPOINT (so surplus fuel cannot move it further). -/
def Reach (n : Nat) (c z : Circ) : Prop :=
  z.peval1 lookupGenv aenv known = z
    ∧ ∀ f, n ≤ f → Circ.pevalAt lookupGenv aenv known f c = z

theorem pevalAt_fix {z : Circ} (hz : z.peval1 lookupGenv aenv known = z) :
    ∀ f, Circ.pevalAt lookupGenv aenv known f z = z := by
  intro f
  induction f with
  | zero => rfl
  | succ g ih =>
      show (if !z.hasCall then z else Circ.pevalAt lookupGenv aenv known g
              (z.peval1 lookupGenv aenv known)) = z
      by_cases h : z.hasCall
      · rw [if_neg (by simp [h]), hz, ih]
      · rw [if_pos (by simp [h])]

theorem pevalAt_noCall {c : Circ} (hc : c.hasCall = false) :
    ∀ f, Circ.pevalAt lookupGenv aenv known f c = c := by
  intro f
  cases f with
  | zero => rfl
  | succ g => show (if !c.hasCall then c else _) = c; rw [if_pos (by simp [hc])]

theorem Reach.stable {c : Circ} (hz : c.peval1 lookupGenv aenv known = c) :
    Reach aenv known 0 c c :=
  ⟨hz, fun f _ => pevalAt_fix aenv known hz f⟩

theorem Reach.mono {n m : Nat} {c z : Circ} (h : Reach aenv known n c z) (hnm : n ≤ m) :
    Reach aenv known m c z :=
  ⟨h.1, fun f hmf => h.2 f (le_trans hnm hmf)⟩

theorem Reach.step {n : Nat} {c z : Circ}
    (h : Reach aenv known n (c.peval1 lookupGenv aenv known) z) (hc : c.hasCall = true) :
    Reach aenv known (n + 1) c z := by
  refine ⟨h.1, ?_⟩
  intro f hnf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  show (if !c.hasCall then c else Circ.pevalAt lookupGenv aenv known g
          (c.peval1 lookupGenv aenv known)) = z
  rw [if_neg (by simp [hc])]
  exact h.2 g (by omega)

/-- Peeling one pass off the LEFT — the lemma that lets `seq` recurse. -/
theorem Reach.pred {n m : Nat} {c z : Circ} (h : Reach aenv known n c z) (hnm : n ≤ m + 1) :
    Reach aenv known m (c.peval1 lookupGenv aenv known) z := by
  refine ⟨h.1, ?_⟩
  intro f hmf
  by_cases hc : c.hasCall
  · have hstep := h.2 (f + 1) (by omega)
    rw [show Circ.pevalAt lookupGenv aenv known (f + 1) c
          = Circ.pevalAt lookupGenv aenv known f (c.peval1 lookupGenv aenv known) from by
        show (if !c.hasCall then c else _) = _
        rw [if_neg (by simp [hc])]] at hstep
    exact hstep
  · have hcf : c.hasCall = false := by simpa using hc
    have hcz : c = z := by
      have := h.2 (max n f) (by omega)
      rwa [pevalAt_noCall aenv known hcf] at this
    subst hcz
    rw [h.1]
    exact pevalAt_fix aenv known h.1 f

theorem Reach.seq_aux : ∀ (f n : Nat) (A B za zb : Circ),
    Reach aenv known n A za → Reach aenv known n B zb →
    n ≤ f → Circ.pevalAt lookupGenv aenv known f (A ⨾ B) = (za ⨾ zb) := by
  intro f
  induction f with
  | zero =>
      intro n A B za zb hA hB hnf
      have hn : n = 0 := by omega
      subst hn
      show (A ⨾ B) = _
      rw [← hA.2 0 (by omega), ← hB.2 0 (by omega)]
      rfl
  | succ g ih =>
      intro n A B za zb hA hB hnf
      show (if !(A ⨾ B).hasCall then (A ⨾ B) else Circ.pevalAt lookupGenv aenv known g
              ((A ⨾ B).peval1 lookupGenv aenv known)) = _
      by_cases hc : (A ⨾ B).hasCall
      · rw [if_neg (by simp [hc])]
        exact ih (n - 1) _ _ za zb (hA.pred aenv known (by omega))
          (hB.pred aenv known (by omega)) (by omega)
      · rw [if_pos (by simp [hc])]
        have hc' : A.hasCall = false ∧ B.hasCall = false := by
          simp only [Circ.hasCall, Bool.or_eq_true, not_or] at hc
          simpa using hc
        rw [← hA.2 (max n 0) (by omega), ← hB.2 (max n 0) (by omega),
          pevalAt_noCall aenv known hc'.1, pevalAt_noCall aenv known hc'.2]

theorem Reach.seq {n : Nat} {A B za zb : Circ}
    (hA : Reach aenv known n A za) (hB : Reach aenv known n B zb) :
    Reach aenv known n (A ⨾ B) (za ⨾ zb) :=
  ⟨by show (Circ.peval1 _ _ _ za ⨾ Circ.peval1 _ _ _ zb) = _; rw [hA.1, hB.1],
   fun f hnf => Reach.seq_aux aenv known f n A B za zb hA hB hnf⟩

/-- `ConvC n c ce` — `pevalAt` at any fuel `≥ n` reaches a fixpoint whose symbolic cost is `ce`. -/
def ConvC (n : Nat) (c : Circ) (ce : CostExpr) : Prop :=
  ∃ z : Circ, Reach aenv known n c z ∧ Circ.costSymN 0 z = some ce

theorem ConvC.stable {c : Circ} {ce : CostExpr}
    (hz : c.peval1 lookupGenv aenv known = c) (hc : Circ.costSymN 0 c = some ce) :
    ConvC aenv known 0 c ce := ⟨c, Reach.stable aenv known hz, hc⟩

theorem ConvC.mono {n m : Nat} {c : Circ} {ce : CostExpr}
    (h : ConvC aenv known n c ce) (hnm : n ≤ m) : ConvC aenv known m c ce := by
  obtain ⟨z, hr, hc⟩ := h; exact ⟨z, hr.mono aenv known hnm, hc⟩

theorem ConvC.step {n : Nat} {c : Circ} {ce : CostExpr}
    (h : ConvC aenv known n (c.peval1 lookupGenv aenv known) ce) (hc : c.hasCall = true) :
    ConvC aenv known (n + 1) c ce := by
  obtain ⟨z, hr, hcc⟩ := h; exact ⟨z, hr.step aenv known hc, hcc⟩

theorem ConvC.seq {n : Nat} {A B : Circ} {ca cb : CostExpr}
    (hA : ConvC aenv known n A ca) (hB : ConvC aenv known n B cb) :
    ConvC aenv known n (A ⨾ B) (.add ca cb) := by
  obtain ⟨za, hra, hca⟩ := hA
  obtain ⟨zb, hrb, hcb⟩ := hB
  refine ⟨za ⨾ zb, hra.seq aenv known hrb, ?_⟩
  show (match Circ.costSymN 0 za, Circ.costSymN 0 zb with
        | some x, some y => some (CostExpr.add x y) | _, _ => none) = _
  rw [hca, hcb]

end Conv


/-! ## §3a. THE `peval1` STEP LEMMAS -/

section Step
variable (aenv : ArrEnv) (known : VarEnv)

def segNodeP (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr) : Circ :=
  Circ.CCX a8 (.add a2 (.sub a0 (.lit 1))) (.add a3 (.sub a0 (.lit 1)))
  ⨾ segBodyE (.sub a0 (.lit 1)) a1 a2 a3 a4 a5 a6 a7 (.add a3 (.sub a0 (.lit 1)))
      (.add a9 (.pow (.lit 2) (.sub a0 (.lit 1)))) a10 a11
  ⨾ Circ.CX a8 (.add a3 (.sub a0 (.lit 1)))
  ⨾ segBodyE (.sub a0 (.lit 1)) a1 a2 a3 a4 a5 a6 a7 (.add a3 (.sub a0 (.lit 1))) a9 a10
      (.sub (.add a11 (.pow (.lit 2) (.sub a0 (.lit 1)))) (.lit 1))
  ⨾ Circ.CX a8 (.add a3 (.sub a0 (.lit 1)))
  ⨾ Circ.H (.add a3 (.sub a0 (.lit 1)))
  ⨾ Circ.measure (.add a3 (.sub a0 (.lit 1))) (.sub (.add a11 (.pow (.lit 2) a0)) (.lit 2))
  ⨾ Circ.cif (.sub (.add a11 (.pow (.lit 2) a0)) (.lit 2))
      ((Circ.H (.add a2 (.sub a0 (.lit 1)))
        ⨾ Circ.CX a8 (.add a2 (.sub a0 (.lit 1)))
        ⨾ Circ.H (.add a2 (.sub a0 (.lit 1))))
       ⨾ Circ.X (.add a3 (.sub a0 (.lit 1))))

theorem peval1_segNodeE (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr) :
    (segNodeE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11).peval1 lookupGenv aenv known
      = segNodeP a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := rfl

theorem hasCall_segBodyE (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr) :
    (segBodyE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11).hasCall = true := rfl

theorem peval1_segLeafE (hj : (known.map (·.1)).contains "j" = false)
    (a1 a4 a5 a6 a7 a8 a9 a10 : GExpr) :
    (segLeafE a1 a4 a5 a6 a7 a8 a9 a10).peval1 lookupGenv aenv known
      = segLeafE a1 a4 a5 a6 a7 a8 a9 a10 := by
  show Circ.forRange "j" (.lit 0) a1
      (Circ.peval1 lookupGenv aenv known _) = _
  congr 1
  show (if (GPred.freeVars (known.map (·.1))
              (GPred.testBit (.idx "T" (.add a10 a9))
                 (.sub (.sub a1 (.lit 1)) (.var "j")))).isEmpty then _ else _) = _
  rw [if_neg ?hne]
  case hne =>
    simp only [GPred.freeVars, FormalRV.Symbolic.NExpr.freeVars, hj, if_false, Bool.false_eq_true]
    simp
  rfl

theorem peval1_segBodyE_zero (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr)
    (h0 : a0.eval known aenv = 0)
    (hfv : (a0.freeVars (known.map (·.1))).isEmpty = true) :
    (segBodyE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11).peval1 lookupGenv aenv known
      = (segLeafE a1 a4 a5 a6 a7 a8 a9 a10).peval1 lookupGenv aenv known := by
  show (if (GPred.freeVars (known.map (·.1)) (GPred.nonzero a0)).isEmpty then
          (if GPred.eval known aenv (GPred.nonzero a0) then _ else _) else _) = _
  rw [if_pos (by simpa [GPred.freeVars] using hfv),
    if_neg (by simp [GPred.eval, h0])]

theorem peval1_segBodyE_succ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr) (d : Nat)
    (h0 : a0.eval known aenv = d + 1)
    (hfv : (a0.freeVars (known.map (·.1))).isEmpty = true) :
    (segBodyE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11).peval1 lookupGenv aenv known
      = segNodeP a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
  show (if (GPred.freeVars (known.map (·.1)) (GPred.nonzero a0)).isEmpty then
          (if GPred.eval known aenv (GPred.nonzero a0) then _ else _) else _) = _
  rw [if_pos (by simpa [GPred.freeVars] using hfv),
    if_pos (by simp [GPred.eval, h0])]
  exact peval1_segNodeE aenv known _ _ _ _ _ _ _ _ _ _ _ _

end Step


/-! ## §3b. THE SYMBOLIC COST OF THE TREE, AND THE INDUCTION ON THE RECURSION -/

def segCE : Nat → GExpr → GExpr → GExpr → GExpr → CostExpr
  | 0, _, a1, a9, a10 =>
      .sum "j" (.lit 0) a1
        (.iteE (.testBit (.idx "T" (.add a10 a9)) (.sub (.sub a1 (.lit 1)) (.var "j")))
          (.lit { cliff := 1 }) (.lit ({} : Cost)))
  | d+1, a0, a1, a9, a10 =>
      .add (.lit { t := 7, toff := 1 })
        (.add (segCE d (.sub a0 (.lit 1)) a1 (.add a9 (.pow (.lit 2) (.sub a0 (.lit 1)))) a10)
          (.add (.lit { cliff := 1 })
            (.add (segCE d (.sub a0 (.lit 1)) a1 a9 a10)
              (.add (.lit { cliff := 1 })
                (.add (.lit { cliff := 1 })
                  (.add (.lit { meas := 1 })
                    (.add (.add (.lit { cliff := 1 })
                            (.add (.lit { cliff := 1 }) (.lit { cliff := 1 })))
                          (.lit { cliff := 1 }))))))))

section Induction
variable (aenv : ArrEnv) (known : VarEnv)

theorem costSymN_segLeafE (a1 a4 a5 a6 a7 a8 a9 a10 : GExpr) :
    Circ.costSymN 0 (segLeafE a1 a4 a5 a6 a7 a8 a9 a10) = some (segCE 0 (.lit 0) a1 a9 a10) := rfl

/-- ★★★★★ **THE INDUCTION ON THE `unaryQROMSegCoh` RECURSION, ON THE `R` RAIL.** -/
theorem seg_ConvC (hj : (known.map (·.1)).contains "j" = false) :
    ∀ (d e : Nat) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : GExpr),
      a0.eval known aenv = d →
      (a0.freeVars (known.map (·.1))).isEmpty = true →
      ConvC aenv known (d + 1 + e) (segBodyE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
        (segCE d a0 a1 a9 a10) := by
  intro d
  induction d with
  | zero =>
      intro e a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 h0 hfv
      rw [show 0 + 1 + e = e + 1 from by omega]
      refine ConvC.step aenv known ?_ (hasCall_segBodyE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
      rw [peval1_segBodyE_zero aenv known a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 h0 hfv,
        peval1_segLeafE aenv known hj]
      exact ConvC.mono aenv known
        (ConvC.stable aenv known (peval1_segLeafE aenv known hj a1 a4 a5 a6 a7 a8 a9 a10)
          (costSymN_segLeafE a1 a4 a5 a6 a7 a8 a9 a10)) (Nat.zero_le e)
  | succ d ih =>
      intro e a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 h0 hfv
      rw [show d + 1 + 1 + e = (d + 1 + e) + 1 from by omega]
      refine ConvC.step aenv known ?_ (hasCall_segBodyE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
      rw [peval1_segBodyE_succ aenv known a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 d h0 hfv]
      have hsub0 : (GExpr.sub a0 (.lit 1)).eval known aenv = d := by
        show a0.eval known aenv - 1 = d
        rw [h0]; omega
      have hsubfv : ((GExpr.sub a0 (.lit 1)).freeVars (known.map (·.1))).isEmpty = true := by
        simp only [FormalRV.Symbolic.NExpr.freeVars, List.append_nil]
        exact hfv
      have hstab : ∀ (c : Circ) (ce : CostExpr), c.peval1 lookupGenv aenv known = c →
          Circ.costSymN 0 c = some ce → ConvC aenv known (d + 1 + e) c ce :=
        fun c ce h1 h2 => ConvC.mono aenv known (ConvC.stable aenv known h1 h2) (Nat.zero_le _)
      show ConvC aenv known (d + 1 + e) (segNodeP a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) _
      refine ConvC.seq aenv known (hstab _ _ rfl rfl) ?_
      refine ConvC.seq aenv known (ih e _ a1 a2 a3 a4 a5 a6 a7 _ _ a10 a11 hsub0 hsubfv) ?_
      refine ConvC.seq aenv known (hstab _ _ rfl rfl) ?_
      refine ConvC.seq aenv known (ih e _ a1 a2 a3 a4 a5 a6 a7 _ a9 a10 _ hsub0 hsubfv) ?_
      refine ConvC.seq aenv known (hstab _ _ rfl rfl) ?_
      refine ConvC.seq aenv known (hstab _ _ rfl rfl) ?_
      exact ConvC.seq aenv known (hstab _ _ rfl rfl) (hstab _ _ rfl rfl)

end Induction


/-! ## §3c. THE WHOLE PROGRAM -/

section Whole
variable (aenv : ArrEnv) (known : VarEnv)

/-- The twelve arguments the program hands the recursion, as EXPRESSIONS. -/
theorem peval1_lookupProg :
    lookupProg.peval1 lookupGenv aenv known
      = (Circ.X (.var "ctrl") ⨾ Circ.call "unaryQROMSegCoh"
          [.var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase", .var "posStride",
           .var "W", .lit 0, .var "ctrl", .lit 0, .lit 0, .add (.var "ctrl") (.lit 1)]
          MapExpr.idM) := rfl

theorem peval1_lookupProg2 :
    (lookupProg.peval1 lookupGenv aenv known).peval1 lookupGenv aenv known
      = (Circ.X (.var "ctrl")
          ⨾ segBodyE (.var "d") (.var "W") (.var "addrBase") (.var "ancBase") (.var "posBase")
              (.var "posStride") (.var "W") (.lit 0) (.var "ctrl") (.lit 0) (.lit 0)
              (.add (.var "ctrl") (.lit 1))) := rfl

/-- ★ The whole program's symbolic cost: the opening `X(ctrl)` plus the tree. -/
def lookupCE (d : Nat) : CostExpr :=
  .add (.lit { cliff := 1 }) (segCE d (.var "d") (.var "W") (.lit 0) (.lit 0))

theorem lookup_ConvC (hj : (known.map (·.1)).contains "j" = false) (d e : Nat)
    (hd : GExpr.eval known aenv (.var "d") = d)
    (hfv : ((GExpr.var "d").freeVars (known.map (·.1))).isEmpty = true) :
    ConvC aenv known (d + 3 + e) lookupProg (lookupCE d) := by
  rw [show d + 3 + e = (d + 1 + e) + 1 + 1 from by omega]
  refine ConvC.step aenv known (ConvC.step aenv known ?_ ?_) rfl
  · rw [peval1_lookupProg2 aenv known]
    refine ConvC.seq aenv known
      (ConvC.mono aenv known (ConvC.stable aenv known rfl rfl) (Nat.zero_le _)) ?_
    exact seg_ConvC aenv known hj d e _ _ _ _ _ _ _ _ _ _ _ _ hd hfv
  · rw [peval1_lookupProg aenv known]; rfl

end Whole


/-! ## §4. THE VALUE OF THE SYMBOLIC COST -/

/-- `∑_{k < n} g k`, on lists — the shape the tree's leaf-order fold produces. -/
def rangeSum (n : Nat) (g : Nat → Nat) : Nat := ((List.range n).map g).sum

theorem rangeSum_add (m : Nat) (g : Nat → Nat) : ∀ n : Nat,
    rangeSum (m + n) g = rangeSum m g + rangeSum n (fun k => g (m + k)) := by
  intro n
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
      show rangeSum (m + n + 1) g = _
      simp only [rangeSum, List.range_succ, List.map_append, List.sum_append] at *
      rw [ih]
      simp
      omega

theorem range_map_rev : ∀ n : Nat,
    (List.range n).map (fun j => n - 1 - j) = (List.range n).reverse := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      conv_lhs => rw [List.range_succ_eq_map]
      conv_rhs => rw [List.range_succ]
      rw [List.reverse_append]
      simp only [List.map_cons, List.map_map, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]
      rw [← ih, Nat.add_sub_cancel, Nat.sub_zero]
      congr 1
      apply List.map_congr_left
      intro a _
      simp only [Function.comp_apply]
      omega

/-- ★ The leaf loop counts the word's bits IN THE WINDOW, and the `W-1-j` reversal does not
change the count. -/
theorem filter_rev_len (n : Nat) (p : Nat → Bool) :
    ((List.range n).filter (fun j => p (n - 1 - j))).length
      = ((List.range n).filter p).length := by
  have h : ((List.range n).map (fun j => n - 1 - j)).filter p
      = ((List.range n).filter (fun j => p (n - 1 - j))).map (fun j => n - 1 - j) := by
    rw [List.filter_map]; rfl
  have h2 := congrArg List.length h
  rw [range_map_rev n, List.length_map] at h2
  rw [← h2, List.filter_reverse, List.length_reverse]

section Eval
variable (aenv : ArrEnv) (Tf : Nat → Nat)

theorem segCE_eval
    (hT : ∀ (E : VarEnv) (e : GExpr), (GExpr.idx "T" e).eval E aenv = Tf (e.eval E aenv)) :
    ∀ (d : Nat) (a0 a1 a9 a10 : GExpr) (env : VarEnv) (W base tOff : Nat),
    a1.eval env aenv = W →
    (∀ k, a1.eval (("j", k) :: env) aenv = W) →
    (∀ k, a9.eval (("j", k) :: env) aenv = base) →
    (∀ k, a10.eval (("j", k) :: env) aenv = tOff) →
    (∀ k, a0.eval (("j", k) :: env) aenv = d) →
    (segCE d a0 a1 a9 a10).eval env aenv
      = { t := 7 * (2 ^ d - 1), toff := 2 ^ d - 1
        , cliff := 7 * (2 ^ d - 1) + rangeSum (2 ^ d) (fun k => wordPop W (Tf (tOff + base + k)))
        , rot := 0, meas := 2 ^ d - 1 } := by
  intro d
  induction d with
  | zero =>
      intro a0 a1 a9 a10 env W base tOff hW0 hWj hBj hTj _
      show (List.range (a1.eval env aenv - 0)).foldl
          (fun acc k => acc + (if GPred.eval (("j", 0 + k) :: env) aenv
              (GPred.testBit (.idx "T" (.add a10 a9)) (.sub (.sub a1 (.lit 1)) (.var "j")))
            then ({ cliff := 1 } : Cost) else ({} : Cost))) {} = _
      have hbody : ∀ k : Nat,
          (if GPred.eval (("j", 0 + k) :: env) aenv
              (GPred.testBit (.idx "T" (.add a10 a9)) (.sub (.sub a1 (.lit 1)) (.var "j")))
            then ({ cliff := 1 } : Cost) else ({} : Cost))
          = (if (fun j => (Tf (tOff + base)).testBit (W - 1 - j)) k
              then ({ cliff := 1 } : Cost) else ({} : Cost)) := by
        intro k
        have hg : GPred.eval (("j", 0 + k) :: env) aenv
              (GPred.testBit (.idx "T" (.add a10 a9)) (.sub (.sub a1 (.lit 1)) (.var "j")))
            = (Tf (tOff + base)).testBit (W - 1 - k) := by
          show (GExpr.eval (("j", 0 + k) :: env) aenv (.idx "T" (.add a10 a9))).testBit _ = _
          rw [hT]
          show (Tf (a10.eval (("j", 0+k) :: env) aenv + a9.eval (("j", 0+k) :: env) aenv)).testBit
              (a1.eval (("j", 0+k) :: env) aenv - 1 -
                GExpr.eval (("j", 0 + k) :: env) aenv (.var "j")) = _
          rw [hTj, hBj, hWj]
          congr 2
          show (0 + k) = k
          omega
        rw [hg]
      simp only [hbody, hW0, Nat.sub_zero]
      rw [FormalRV.Examples.DJ.Spec.foldl_guard_cost]
      simp only [Nat.pow_zero, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      have : rangeSum 1 (fun k => wordPop W (Tf (tOff + base + k))) = wordPop W (Tf (tOff + base)) := by
        simp [rangeSum]
      rw [this, filter_rev_len W (fun i => (Tf (tOff + base)).testBit i)]
      simp [wordPop]
  | succ d ih =>
      intro a0 a1 a9 a10 env W base tOff hW0 hWj hBj hTj hDj
      have hd0 : ∀ k, (GExpr.sub a0 (.lit 1)).eval (("j", k) :: env) aenv = d := by
        intro k
        show a0.eval (("j", k) :: env) aenv - 1 = d
        rw [hDj]; omega
      have hb1 : ∀ k, (GExpr.add a9 (.pow (.lit 2) (.sub a0 (.lit 1)))).eval
          (("j", k) :: env) aenv = base + 2 ^ d := by
        intro k
        show a9.eval (("j", k) :: env) aenv
            + 2 ^ (a0.eval (("j", k) :: env) aenv - 1) = _
        rw [hBj, hDj, Nat.add_sub_cancel]
      have hL := ih (.sub a0 (.lit 1)) a1 (.add a9 (.pow (.lit 2) (.sub a0 (.lit 1)))) a10 env
        W (base + 2 ^ d) tOff hW0 hWj hb1 hTj hd0
      have hR := ih (.sub a0 (.lit 1)) a1 a9 a10 env W base tOff hW0 hWj hBj hTj hd0
      show CostExpr.eval env aenv (.lit { t := 7, toff := 1 })
          + (CostExpr.eval env aenv (segCE d _ a1 _ a10)
            + (CostExpr.eval env aenv (.lit { cliff := 1 })
              + (CostExpr.eval env aenv (segCE d _ a1 a9 a10)
                + (CostExpr.eval env aenv (.lit { cliff := 1 })
                  + (CostExpr.eval env aenv (.lit { cliff := 1 })
                    + (CostExpr.eval env aenv (.lit { meas := 1 })
                      + (CostExpr.eval env aenv
                          (.add (.lit { cliff := 1 })
                            (.add (.lit { cliff := 1 }) (.lit { cliff := 1 })))
                        + CostExpr.eval env aenv (.lit { cliff := 1 })))))))) = _
      rw [hL, hR]
      have hfe : (fun k => wordPop W (Tf (tOff + base + (2 ^ d + k))))
          = (fun k => wordPop W (Tf (tOff + (base + 2 ^ d) + k))) := by
        funext k; congr 2; omega
      have hsplit : rangeSum (2 ^ (d + 1)) (fun k => wordPop W (Tf (tOff + base + k)))
          = rangeSum (2 ^ d) (fun k => wordPop W (Tf (tOff + base + k)))
            + rangeSum (2 ^ d) (fun k => wordPop W (Tf (tOff + (base + 2 ^ d) + k))) := by
        rw [show (2:Nat) ^ (d + 1) = 2 ^ d + 2 ^ d from by ring, rangeSum_add]
        congr 1
        exact congrArg _ hfe
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hpow : (2:Nat) ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      rw [hsplit, hpow]
      simp only [CostExpr.eval, FormalRV.Examples.DJ.Spec.cost_add_eq, Cost.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

end Eval


/-! ## §5. `R_holds`, DISCHARGED -/

theorem foldl_add_eq_sum : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.sum := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x xs ih => intro a; rw [List.foldl_cons, ih]; simp; omega

theorem rangeSum_eq_tablePop (d W : Nat) (tbl : List Nat) :
    rangeSum (2 ^ d) (fun k => wordPop W (tbl.getD (0 + 0 + k) 0)) = tablePop d W tbl := by
  show ((List.range (2 ^ d)).map _).sum = _
  rw [tablePop, foldl_add_eq_sum]
  simp

/-- ★★★★★★ **DISCHARGED — `lookupSpec`'s `R_holds`, ∀ `d`, ∀ `tbl`.** -/
theorem lookup_R_count_holds (d : Nat) (tbl : List Nat) : lookup_R_count d tbl := by
  refine ⟨lookupCE d, ?_, ?_⟩
  · obtain ⟨z, hreach, hcost⟩ :=
      lookup_ConvC (lookupAenv tbl) (lookupRknown d) rfl d (5 * d + 7) rfl rfl
    show Circ.costSymN 0 _ = _
    rw [hreach.2 (lookupRfuel d) (by
      show d + 3 + (5 * d + 7) ≤ 6 * d + 10
      omega)]
    exact hcost
  · intro W addrBase ancBase posBase posStride ctrl
    show CostExpr.eval _ _ (.lit { cliff := 1 })
        + CostExpr.eval _ _ (segCE d (.var "d") (.var "W") (.lit 0) (.lit 0)) = _
    rw [segCE_eval (lookupAenv tbl) (fun k => tbl.getD k 0) (fun _ _ => rfl) d
      (.var "d") (.var "W") (.lit 0) (.lit 0)
      (lookupEnv d W addrBase ancBase posBase posStride ctrl) W 0 0
      rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
    rw [rangeSum_eq_tablePop d W tbl]
    show ({ cliff := 1 } : Cost) + _ = _
    simp only [FormalRV.Examples.DJ.Spec.cost_add_eq, lookupCost, Cost.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-- ★ …and in the record's own `R_holds` shape. -/
theorem lookup_R_holds (d : Nat) (tbl : List Nat) :
    ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
        lookupProg) = some ce ∧ lookupRcount d tbl ce :=
  lookup_R_count_holds d tbl

/-- ★★★ **THE ∀-`d` READING (§10) — DISCHARGED.** -/
theorem lookup_R_count_at_every_d_holds : lookup_R_count_at_every_d :=
  fun d tbl _ _ => lookup_R_count_holds d tbl


/-! ## §6. THE SLOT-PIN — FIVE OF SEVEN FIELDS SUPPLIED

⚠⚠★★★★★★ **THIS DOES NOT MAKE LOOKUP CLOSE, AND SAYING SO IS THE POINT OF THE NOTE.**  `hS` here
is the SAME hypothesis `lookupSpec_fourSlotsFilled` takes, and it is UNPROVED at every point.  It
is exactly one slot better than its predecessor and no better than that.

⚠⚠⚠★★★★★★ **AND UNTIL 2026-08-20 IT WAS WORSE THAN UNPROVED — IT WAS REFUTED.**  This note read:
*"`LookupStructure.lookupS_holds_is_refuted_at_demoTbl` PROVES it uninhabited at
`(d, tbl) = (1, demoTbl)`.  So this is still a function that cannot be applied at that index."*
That was true and it made the whole slot-pin — and `lookup_A_holds_of_S`'s discharge of `A_holds`
inside it — VACUOUS.  `hS` now carries `lookupS_recorded` (`Lookup.lean` §4-bis), the record-sliced
reading Gidney's X-basis release can actually meet, and the refutation no longer applies to it.
⚠ The `S` line is still OPEN; it is now open rather than false. -/
noncomputable def lookupSpec_fiveSlotsFilled (d : Nat) (tbl : List Nat)
    (hS : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
        (lookupAenv tbl) dim env 0 = some C → lookupS_recorded d tbl dim env C)
    (hRdepth : lookupRdepth d tbl) : FormalRV.QParamSpec.GadgetSpec :=
  lookupSpec_fourSlotsFilled d tbl hS (lookup_R_count_holds d tbl) hRdepth

/-- ★ The slot-pinned record still carries THE program, THE table and THE fuel. -/
theorem lookupSpec_fiveSlotsFilled_prog (d : Nat) (tbl : List Nat) (hS : _)
    (hRdepth : lookupRdepth d tbl) :
    (lookupSpec_fiveSlotsFilled d tbl hS hRdepth).prog = FormalRV.QParamSpec.Programs.lookup
      ∧ (lookupSpec_fiveSlotsFilled d tbl hS hRdepth).aenv = lookupAenv tbl
      ∧ (lookupSpec_fiveSlotsFilled d tbl hS hRdepth).fuel [] = 6 * d + 10 :=
  ⟨rfl, rfl, rfl⟩

/-- ★ TYPE-LEVEL PIN: `lookup_R_count_holds` inhabits EXACTLY the `hR` slot, unedited. -/
theorem hR_discharged (d : Nat) (tbl : List Nat) :
    ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
        lookupProg) = some ce ∧ lookupRcount d tbl ce :=
  lookup_R_count_holds d tbl

/-! ## §6-bis. ⚠⚠★★★★★★ THE ONE INDEX AT WHICH `hS` *IS* INHABITED — AND WHY TAKING IT WOULD BE
FRAUD

A reader looking for an index where the record DOES close will find exactly one, and it
is the degeneracy `LookupW.hd` exists to exclude: at `d = 0` the premise `lookupW 0 tbl dim env`
is FALSE at every `dim` and every `env`, so `hS` is inhabited VACUOUSLY and asserts nothing.

⚠⚠★★★★★★ **THIS SECTION OPENED WITH `lookupS_holds_is_refuted_at_demoTbl` UNTIL 2026-08-20, AND
THAT SENTENCE IS RETIRED WITH THE CLAUSE IT WAS ABOUT.**  It read: *"`lookupS_holds_is_refuted_at_demoTbl`
shows `hS` is UNINHABITED at `(d, tbl) = (1, demoTbl)`."*  True of the OLD `hS` (`lookupS`); the
`hS` above is `lookupS_recorded` and no refutation of it exists at the shipped lowering.
⚠ **THE `d = 0` TRAP BELOW IS UNCHANGED AND IS THE REASON THIS SECTION SURVIVES.**  The `S` field
moved, the vacuity at `d = 0` did not: `lookupW_at_d_zero_is_empty` is a statement about the
PREMISE and is blind to which postcondition sits under it.  ⇒ an inhabited Lookup `GadgetSpec`
obtained at `d = 0` is still worth nothing, whichever `S` it carries.  ★ That the CORRECTED `S`
line has content at `d ≥ 1` is a separate fact and it is proved separately, by the negative control
`Lookup.lean`'s `lookupS_recorded_fails_at_the_old_lowering` at `(d, tbl) = (1, demoTbl)`, an index
`lookupW_is_inhabited` admits.

⚠ It is proved here rather than left implicit for one reason: `lookupSpec_fiveSlotsFilled 0 tbl`
now needs only `lookupRdepth 0 tbl`, and `lookupRdepth 0 tbl` is the EASY case of the depth
obligation — at `d = 0` the elaborate contains no `CCX` at all, so `layerWidths` is `[]`,
`toffoliDepth = 0 = 2^0 - 1` and `maxLayerWidth = 0 ≤ 1` hold for a completely uninformative
reason (`Lookup.lean` §11 item 7 is the same trap, on the other side).  ⇒ **an inhabited
`GadgetSpec` for Lookup is reachable at `d = 0` and would be worth nothing.**  Anyone assembling
one must state that; this section is the statement.  ★ `d_zero_is_a_real_degeneracy`
(`Lookup.lean` §8) is the independent evidence that `d = 0` is a degeneracy of the PROGRAM and not
merely of the precondition. -/
theorem lookup_S_at_d_zero_is_vacuous (tbl : List Nat) : lookup_S 0 tbl := by
  intro dim env hw
  obtain ⟨W, addrBase, ancBase, posBase, posStride, ctrl, _, hW⟩ := hw
  exact absurd hW.hd (by omega)

/-- ★ …and the vacuity is attributable: it is the PREMISE that is empty, not the conclusion that is
    weak.  At `d = 0` no `dim`/`env` satisfies `lookupW`. -/
theorem lookupW_at_d_zero_is_empty (tbl : List Nat) (dim : Nat) (env : VarEnv) :
    ¬ lookupW 0 tbl dim env := by
  intro hw
  obtain ⟨W, addrBase, ancBase, posBase, posStride, ctrl, _, hW⟩ := hw
  exact absurd hW.hd (by omega)

/-! ## §7. VERIFIER GATE -/

#print axioms segCohE_defines
#print axioms seg_ConvC
#print axioms segCE_eval
#print axioms lookup_R_count_holds
#print axioms lookup_R_count_at_every_d_holds

#verify_clean FormalRV.Examples.Lookup.Spec.segCohE_defines
#verify_clean FormalRV.Examples.Lookup.Spec.pevalAt_fix
#verify_clean FormalRV.Examples.Lookup.Spec.pevalAt_noCall
#verify_clean FormalRV.Examples.Lookup.Spec.Reach.pred
#verify_clean FormalRV.Examples.Lookup.Spec.Reach.seq
#verify_clean FormalRV.Examples.Lookup.Spec.ConvC.seq
#verify_clean FormalRV.Examples.Lookup.Spec.peval1_segNodeE
#verify_clean FormalRV.Examples.Lookup.Spec.peval1_segLeafE
#verify_clean FormalRV.Examples.Lookup.Spec.peval1_segBodyE_zero
#verify_clean FormalRV.Examples.Lookup.Spec.peval1_segBodyE_succ
#verify_clean FormalRV.Examples.Lookup.Spec.seg_ConvC
#verify_clean FormalRV.Examples.Lookup.Spec.peval1_lookupProg
#verify_clean FormalRV.Examples.Lookup.Spec.peval1_lookupProg2
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_ConvC
#verify_clean FormalRV.Examples.Lookup.Spec.range_map_rev
#verify_clean FormalRV.Examples.Lookup.Spec.filter_rev_len
#verify_clean FormalRV.Examples.Lookup.Spec.rangeSum_add
#verify_clean FormalRV.Examples.Lookup.Spec.segCE_eval
#verify_clean FormalRV.Examples.Lookup.Spec.rangeSum_eq_tablePop
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_R_count_holds
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_R_holds
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_R_count_at_every_d_holds
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_S_at_d_zero_is_vacuous
#verify_clean FormalRV.Examples.Lookup.Spec.lookupW_at_d_zero_is_empty
#verify_clean FormalRV.Examples.Lookup.Spec.lookupSpec_fiveSlotsFilled_prog

end FormalRV.Examples.Lookup.Spec
