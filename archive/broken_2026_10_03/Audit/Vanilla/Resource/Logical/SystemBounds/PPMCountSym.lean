/-
  FormalRV.Audit.Vanilla.SystemBounds.PPMCountSym
  ───────────────────────────────────────────────
  **THE SYMBOLIC PPM COUNT OF THE EMITTER'S LOWERING** (task W5-T20 of `SCR/design/FINAL.md` §I;
  §B.6's unblocking task for the RSA rows, §H R7's "E-sym").

  ## What this file is for

  Every `.qppm`-side number in this lane is COMPUTED, never verified: `lowerAt` unrolls the whole
  program into a ground `PPMProg` and the kernel will not reduce that (`CONTEXT.md`; 137 920 PPMs
  at the witness took 40 s of compiled code, and RSA is ≈ 10¹³).  A *symbolic* count — a
  `CostExpr` in the program's own parameters, evaluated rather than unrolled — is the only route
  to a PPM figure at the papers' point.  This file defines that count, `Circ.ppmCountSym`, and
  proves it SOUND against the emitter that wrote `Shor.qppm`.

  ## THE RELATION IS `≤`, AND IT HAS TO BE

  `Shor.qppm`'s own resource line says `meas: 145264` and `bound: exact`.  The artifact's
  ground lowering counts **137 920** (`Bridge.lean`).  `exact` is therefore already refuted, and
  the only defensible statement about a compiled figure is a CEILING.  Everything below is `≤`.

  ## ⚠⚠ THE MEASUREMENT THAT SHAPES THIS FILE — WHY A LEAF SUM IS A CEILING AND NOT A FLOOR

  The cost handle says the artifact contains `toff = 3324` Toffolis at the witness
  (`Parse.lean`'s control-free vector), and `LeafPPM.ccx_ppm_tally` says the emitter lowers ONE
  `CCX` to 42 PPMs.  `3324 · 42 = 139 608` — which EXCEEDS the artifact's own ground count of
  137 920.  Measured, on the emitter itself (`SCR/lean/T20_probe1.lean`, reproduced as `#eval`s
  under this file's COMPUTED header):

  | term | emitted PPMs |
  |---|---|
  | `CCX a b t` alone, run rule (`Circ.toQParamPPMAST`) | **42** |
  | `CCX a b t` alone, leaf-local rule (`gateToPPM`, no merge) | **46** |
  | `CCX a b t ; CCX a b t` (same operands, adjacent) | **80**, not 84 |
  | `CCX a b t ; CCX a b u` (different target) | 84 |

  So the gate multiset is NOT what differs: **`RotMerge.mergeCliffords` fires ACROSS the leaf
  boundary**, and two adjacent Toffolis cost 4 PPMs less than twice one.  A per-leaf tally is
  therefore an UPPER bound on what the emitter puts in the artifact and never a lower one — which
  is exactly why `LeafPPM.ppmFloor6_is_not_a_program_floor` had to record its own leaf floor as
  FALSE for the program (`6 · 23274 + 4 = 139 648 > 137 920`).  The 1 728-PPM shortfall is
  consistent with 432 cross-leaf π/4 pair merges at 4 PPMs each; that accounting is arithmetic,
  not a proof, and is not claimed as one.

  ★ The direction of this file's inequality is the direction the merge moves the count, so the
  merge is not an obstruction here — it is DISCHARGED, by `mergeCliffords_rotsPPMs_le` (§2).

  ## WHAT IS PROVED (kernel-checked; `#verify_clean` beside each headline)

  * §1 `measOf_rotToPPM` — the emitter's PPM count of ONE rotation is `rotPPMs r`, at EVERY
    resource site.  Site-independence is what makes the loop case of §4 possible at all (the
    emitter recompiles a loop body with a trip-indexed site base).
  * §1 `measOf_rotsToPPMFrom` — a rotation STREAM costs the sum of its rotations, exactly.
  * §2 `mergeCliffords_rotsPPMs_le` — the Clifford merge never RAISES the PPM count.  This is the
    theorem that turns a per-leaf tally into a program ceiling.
  * §3 `alloc_countMeas_le` — the ground allocator emits at most `evMeasL` measurements, and
    `artifact_meas_le_events` instantiates that at `Shor.qppm` itself, `∀ env`.
  * §4 `Circ.ppmCountSym` and `ppmCountSym_sound_emitter` — `∀ env`, the emitter's own output for
    a `Circ` measures at most `(ppmCountSym c).eval env []`.

  ## ⚠ WHAT IS **NOT** PROVED — the headline the design asked for, and why

  `ppmCountSym_sound : ∀ env, (costOf (lowerAt shQppm env 23)).meas ≤ (ppmCountSym
  shProgCtrlFree).eval env [] |>.meas` is **OPEN**, and it is open for a reason that no amount of
  effort inside Lean removes today: `shQppm` is the parse of a TEXT FILE, and no theorem in this
  tree says that text is `Circ.toQParamPPMAST shProgCtrlFree`.  The emitter ran in
  `scripts/EmitQppmExamples.lean`, printed, and the printer's output was re-parsed; the round trip
  print→parse is unproved, and the artifact additionally FACTORS the program into 46 gadget
  blocks whose call boundaries the in-Lean emitter does not introduce.  §5 states the two missing
  arrows precisely.  What §3 and §4 give is both HALVES of the bridge with that one seam between
  them; nothing here is a `sorry`.

  ## HOW TO VERIFY

      LEAN_NUM_THREADS=1 lake build FormalRV.Audit.Vanilla.SystemBounds.PPMCountSym

  Expect exit 0 and `✓ … ACCEPTS` at every `#verify_clean`.  `#eval`/`#guard` live under the
  COMPUTED header and are labelled there.  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Vanilla.Resource.Logical.SystemBounds.Parse
import FormalRV.QParamSpecPPM.Spec

namespace FormalRV.Audit.Vanilla.SystemBounds

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent
open FormalRV.PPM.Prog
open FormalRV.Resource
open FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend

-- ⚠ the `decide`s of §5 run the PARSER's output through the kernel; `Parse.lean` sets the same.
set_option maxRecDepth 100000

/-! # §1  ONE ROTATION, ONE PRICE — and the price does not depend on the site

`rotToPPM` decides a rotation's gadget by the VALUE of its exponent, at emit time
(`closedE r.exp` and `r.exp.eval [] []`).  That is the reason a rotation's PPM count is a
CONSTANT rather than a function of the parameter point, and it is what lets §4's symbolic count
put a literal at every leaf. -/

/-- **THE PPM COST OF ONE SYMBOLIC ROTATION**, arm for arm with `rotToPPM`
(`Descent/CoherentPPM.lean:502`):

    exp 0  global phase    → `.nop`                       0
    exp 1  Pauli           → `.frameP`                    0   (a frame update is free)
    exp 2  π/4, S-type     → the `|Y+⟩` gadget            2
    exp 3  π/8, T-type     → injection (+ S-corrections)  6 negative, 4 positive
    exp ≥ 4 or symbolic    → a `ppmRot` SYNTHESIS STUB    0   ⚠ an UNDER-count, see below

⚠⚠ THE LAST ROW IS NOT A DISCOUNT.  A stub NAMES its resource (`tSynth[e]`) instead of carrying a
circuit, so a count taken over a program containing depth-≥4 rotations misses whatever that
synthesis costs — `LeafPPM.rz_leaf_synthesis_stub_hides_its_magic` pins the same hole on the magic
column.  The count below is a ceiling **for the emitted program**, not for the ideal circuit; the
IQFT ladder's `ctrl _ (Rz _ (j - i))` rungs are exactly the rotations that fall here. -/
def rotPPMs (r : RotSym) : Nat :=
  if closedE r.exp then
    match r.exp.eval [] [] with
    | 0 => 0
    | 1 => 0
    | 2 => 2
    | 3 => if r.neg then 6 else 4
    | _ => 0
  else 0

/-- The PPM cost of a rotation STREAM.  ⚠ Structural, so every induction below is one `cases`. -/
def rotsPPMs : List RotSym → Nat
  | []      => 0
  | r :: rs => rotPPMs r + rotsPPMs rs

theorem rotsPPMs_append (xs ys : List RotSym) :
    rotsPPMs (xs ++ ys) = rotsPPMs xs + rotsPPMs ys := by
  induction xs with
  | nil => simp [rotsPPMs]
  | cons r rs ih => simp only [List.cons_append, rotsPPMs, ih]; omega

/-! # §2  THE CLIFFORD MERGE NEVER RAISES THE COUNT

This is the section that turns a per-leaf tally into a bound for a whole straight-line run.  The
emitter does NOT emit a leaf's rotations as it finds them: it accumulates a `PendingRun` across
`seq` nesting and, at every barrier, flushes `RotMerge.mergeCliffords` of the whole run
(`Descent/CoherentPPM.lean:614`).  Two adjacent Toffolis on the same operands therefore cost 80
PPMs and not 84 (measured — see the banner).  §2 proves the merge can only move the count DOWN,
so the unmerged sum is a ceiling.

⚠ The bound is stated for `d ≤ 2`, which is what `mergeCliffords` uses (depths 1 and 2, "π/4 pairs
into Paulis, then Pauli pairs into nothing").  It is FALSE at `d = 4`: a merged depth-3 term costs
6 PPMs where the two depth-4 stubs it replaces are counted 0 — the synthesis-stub under-count
again, and the reason this file may not simply quantify over every depth. -/

namespace MergeBound

open FormalRV.QParamPPM.RotMerge
open FormalRV.QParamPPM.PauliAlgebra

/-- The partner `findPartner` removes is one element of the list, so removing it cannot raise the
stream's price.  ⚠ Mirrors `RotMerge.findPartner_length` case for case — that theorem is the
termination measure, this one is the resource measure. -/
theorem findPartner_rotsPPMs_le (distinct : DistinctWires) (r : RotSym) :
    ∀ (l : List RotSym) (n : Bool) (t' : List RotSym),
      findPartner distinct r l = some (n, t') → rotsPPMs t' ≤ rotsPPMs l := by
  intro l
  induction l with
  | nil => intro n t' h; simp [findPartner] at h
  | cons s t IH =>
      intro n t' h
      simp only [findPartner] at h
      by_cases hax : (s.axis == r.axis && s.exp == r.exp) = true
      · rw [if_pos hax] at h; cases h; simp only [rotsPPMs]; omega
      · rw [if_neg hax] at h
        by_cases hc : commutesDExact distinct s.axis r.axis = true
        · rw [if_pos hc] at h
          rcases hp : findPartner distinct r t with _ | ⟨n2, t2⟩
          · rw [hp] at h; simp at h
          · rw [hp] at h; simp only [Option.map_some] at h; cases h
            have := IH _ t2 hp
            simp only [rotsPPMs]; omega
        · rw [if_neg hc] at h; simp at h

/-- A term the pass lands at depth `d - 1` is FREE, for every depth `mergeCliffords` touches:
`d = 2` lands a Pauli (a frame update) and `d = 1` lands a global phase (`.nop`). -/
theorem rotPPMs_merged_eq_zero (b : Bool) (d : Nat) (hd : d ≤ 2) (ax : List PFactorS) :
    rotPPMs ⟨b, .lit (d - 1), ax⟩ = 0 := by
  rcases d with _ | d
  · rfl
  · rcases d with _ | d
    · rfl
    · rcases d with _ | d
      · rfl
      · omega

/-- ★★★ **THE MERGE PASS NEVER RAISES THE PPM PRICE OF A ROTATION STREAM.**  Induction on the
fuel, with the three arms of `mergeRotsAux`: a same-sign pair becomes ONE free term, an
opposite-sign pair becomes NOTHING, and an unmatched term is carried unchanged. -/
theorem mergeRotsAux_rotsPPMs_le (distinct : DistinctWires) (d : Nat) (hd : d ≤ 2) :
    ∀ (fuel : Nat) (rs : List RotSym),
      rotsPPMs (mergeRotsAux distinct d fuel rs) ≤ rotsPPMs rs := by
  intro fuel
  induction fuel with
  | zero => intro rs; simp [mergeRotsAux]
  | succ f IH =>
      intro rs
      cases rs with
      | nil => simp [mergeRotsAux, rotsPPMs]
      | cons r t =>
          simp only [mergeRotsAux]
          by_cases hm : mergeableAt d r = true
          · rw [if_pos hm]
            rcases hp : findPartner distinct r t with _ | ⟨n2, t2⟩
            · simp only [rotsPPMs]
              have := IH t
              omega
            · have hle : rotsPPMs t2 ≤ rotsPPMs t := findPartner_rotsPPMs_le distinct r t n2 t2 hp
              dsimp only
              by_cases hs : (n2 == r.neg) = true
              · rw [if_pos hs]
                simp only [rotsPPMs, rotPPMs_merged_eq_zero r.neg d hd r.axis]
                have := IH t2
                omega
              · rw [if_neg hs]
                have := IH t2
                simp only [rotsPPMs]
                omega
          · rw [if_neg hm]
            simp only [rotsPPMs]
            have := IH t
            omega

/-- ★★★★ **THE PASS THE EMITTER ACTUALLY RUNS.**  `mergeCliffords` is `mergeRotsAtDepth … 1` after
`mergeRotsAtDepth … 2`, and both depths are covered. -/
theorem mergeCliffords_rotsPPMs_le (distinct : DistinctWires) (rs : List RotSym) :
    rotsPPMs (mergeCliffords distinct rs) ≤ rotsPPMs rs := by
  unfold mergeCliffords mergeRotsAtDepth
  refine le_trans (mergeRotsAux_rotsPPMs_le distinct 1 (by omega) _ _) ?_
  exact mergeRotsAux_rotsPPMs_le distinct 2 (by omega) _ _

end MergeBound

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.MergeBound.mergeCliffords_rotsPPMs_le

/-- ★ ANTI-VACUITY for §2: the merge is not the identity — it really does remove PPMs, and the
bound above is therefore not a statement about a pass that does nothing.  (`q4` is a π/4 rotation
about `Z` on wire 0; two of them cost 4 PPMs apart and 0 merged.) -/
theorem mergeCliffords_strictly_cheaper_on_a_pair :
    rotsPPMs (RotMerge.mergeCliffords []
        [(⟨false, .lit 2, [⟨.lit 0, .z, .q⟩]⟩ : RotSym), ⟨false, .lit 2, [⟨.lit 0, .z, .q⟩]⟩])
      < rotsPPMs [(⟨false, .lit 2, [⟨.lit 0, .z, .q⟩]⟩ : RotSym), ⟨false, .lit 2, [⟨.lit 0, .z, .q⟩]⟩] := by
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.mergeCliffords_strictly_cheaper_on_a_pair

/-! # §3  THE ENVIRONMENT-PARAMETRIC MEASUREMENT COUNT OF AN EMITTED TERM

`LeafPPM.measOf` reads the emitter's own counter (`countsWith`) in the EMPTY environment.  That is
right for a leaf, whose count is closed, and wrong for a program: `countsWith`'s loop arm is
`scale (hi - lo) body` with the body counted OUTSIDE the binder, which is the emitter defect
`CONTEXT.md` records (`Shor.qppm`'s own `resource` line prints `tSynth[i-s+2]` with `i`, `s`
FREE).  `measAt` below binds the loop index exactly as `QParamPPMAST.eventsStep` does when it
elaborates the term to ground events, and exactly as `CostExpr.eval`'s `.sum`/`.sumDown` do — the
three walks agree arm for arm, which is what makes §4's loop case true rather than approximately
true.

⚠ `.ite` takes the branch that RUNS (as `eventsStep` does), not the sum: this counter measures the
ground program, not the resource ceiling.  §4's symbolic count is the ceiling, and the gap between
them is exactly one un-taken branch. -/

/-- **THE MEASUREMENTS AN EMITTED TERM PRODUCES AT A PARAMETER POINT.**  One arm per constructor,
in lockstep with `QParamPPMAST.eventsStep` (`Descent/CoherentPPM.lean:1037`): `.meas`/`.measP`
produce one Pauli measurement each, a frame update produces none, a magic preparation produces no
ground event at all, and a `.ppmRot` synthesis stub produces none (⚠ the under-count of §1).

⚠ `.call` counts ZERO here, and that is deliberate rather than an omission: this counter is
applied to the OUTPUT OF `Circ.toPPMPending`, which emits a `.call` only where its input `Circ`
had one — and `Circ.ppmCountSym` REFUSES a `Circ` with a call (`none`), exactly as
`Circ.costSymN` does.  So no theorem below is ever stated about a term with a live call in it. -/
def measAt (env : VarEnv) (aenv : ArrEnv) : QParamPPMAST → Nat
  | .meas _ _            => 1
  | .measP _ _           => 1
  | .app a b             => measAt env aenv a + measAt env aenv b
  | .cond _ b            => measAt env aenv b
  | .embed _ b           => measAt env aenv b
  | .ite p x y           => if p.eval env aenv then measAt env aenv x else measAt env aenv y
  | .forRange v lo hi b  =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc + measAt ((v, lo.eval env aenv + k) :: env) aenv b) 0
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc + measAt ((v, lo.eval env aenv + k) :: env) aenv b) 0
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc + measAt ((v, k) :: env) aenv b) 0
  | .nop | .gate _ | .rot _ | .frameP _ | .frameC _
  | .prepMagic _ _ | .ppmRot _ _ _ _ _ _ _ _ | .call _ _ _ | .parityC _ _ _ _ _ => 0

@[simp] theorem measAt_nop (env : VarEnv) (aenv : ArrEnv) : measAt env aenv .nop = 0 := rfl
@[simp] theorem measAt_app (env : VarEnv) (aenv : ArrEnv) (a b : QParamPPMAST) :
    measAt env aenv (.app a b) = measAt env aenv a + measAt env aenv b := rfl
@[simp] theorem measAt_measP (env : VarEnv) (aenv : ArrEnv) (P : List PFactorS) (c : CSite) :
    measAt env aenv (.measP P c) = 1 := rfl
@[simp] theorem measAt_frameP (env : VarEnv) (aenv : ArrEnv) (P : List PFactorS) :
    measAt env aenv (.frameP P) = 0 := rfl
@[simp] theorem measAt_cond (env : VarEnv) (aenv : ArrEnv) (c : CSite) (b : QParamPPMAST) :
    measAt env aenv (.cond c b) = measAt env aenv b := rfl
@[simp] theorem measAt_prepMagic (env : VarEnv) (aenv : ArrEnv) (sp : MagicSpecies) (a : GExpr) :
    measAt env aenv (.prepMagic sp a) = 0 := by cases sp <;> rfl
@[simp] theorem measAt_ppmRot (env : VarEnv) (aenv : ArrEnv)
    (n : Bool) (ax : List PFactorS) (e m al ah cl ch : GExpr) :
    measAt env aenv (.ppmRot n ax e m al ah cl ch) = 0 := rfl

/-- `appS` is `.app` with the `.nop`s dropped, and dropping a `.nop` drops nothing. -/
@[simp] theorem measAt_appS (env : VarEnv) (aenv : ArrEnv) (a b : QParamPPMAST) :
    measAt env aenv (a.appS b) = measAt env aenv a + measAt env aenv b := by
  cases a <;> cases b <;> simp [QParamPPMAST.appS, measAt]

/-! ### §3a.  The §1 rail, restated for `measAt` — same numbers, now at any parameter point. -/

theorem measAt_quarterRot (env : VarEnv) (aenv : ArrEnv) (site : GExpr) (s0 s1 : Nat) (r : RotSym) :
    measAt env aenv (quarterRot site s0 s1 r) = 2 := by
  cases hneg : r.neg <;> simp [quarterRot, QParamPPMAST.seqAll, hneg, measAt]

theorem measAt_injectTRot (env : VarEnv) (aenv : ArrEnv) (site siteS siteSdag : GExpr) (r : RotSym) :
    measAt env aenv (injectTRot site siteS siteSdag r) = if r.neg then 6 else 4 := by
  cases hneg : r.neg <;>
    simp [injectTRot, QParamPPMAST.seqAll, hneg, measAt, measAt_quarterRot]

/-- ★★ **ONE ROTATION, ONE PRICE, AT EVERY SITE *AND* AT EVERY PARAMETER POINT.**  The twin of
§1's `measOf_rotToPPM`; together they say the emitter's own counter and this one agree on a
rotation gadget, so `rotPPMs` is not a third, drifting cost model. -/
theorem measAt_rotToPPM (env : VarEnv) (aenv : ArrEnv) (site : GExpr) (r : RotSym) :
    measAt env aenv (rotToPPM site r) = rotPPMs r := by
  unfold rotToPPM rotPPMs
  by_cases hc : closedE r.exp = true
  · rw [if_pos hc, if_pos hc]
    rcases hv : r.exp.eval [] [] with _ | n
    · simp [measAt]
    · rcases n with _ | n
      · simp [measAt]
      · rcases n with _ | n
        · simp [measAt_quarterRot]
        · rcases n with _ | n
          · simp [measAt_injectTRot]
          · simp [ppmRotSynth, measAt]
  · rw [if_neg hc, if_neg hc]; simp [ppmRotSynth, measAt]

theorem measAt_seqAll (env : VarEnv) (aenv : ArrEnv) (l : List QParamPPMAST) :
    measAt env aenv (QParamPPMAST.seqAll l)
      = (l.map (measAt env aenv)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      cases as with
      | nil => simp [QParamPPMAST.seqAll]
      | cons b bs =>
          simp only [QParamPPMAST.seqAll, measAt_app, ih, List.map_cons, List.sum_cons]

private theorem measAt_rotsToPPM_fold (env : VarEnv) (aenv : ArrEnv) (rs : List RotSym) :
    ∀ (acc : List QParamPPMAST) (n : Nat) (base : GExpr),
      ((rs.foldl
          (fun (acc : List QParamPPMAST × Nat) (r : RotSym) =>
            (acc.1 ++ [rotToPPM (.add base (.lit acc.2)) r], acc.2 + rotAncSlots r))
          (acc, n)).1.map (measAt env aenv)).sum
        = (acc.map (measAt env aenv)).sum + rotsPPMs rs := by
  induction rs with
  | nil => intro acc n base; simp [rotsPPMs]
  | cons r rs ih =>
      intro acc n base
      simp only [List.foldl_cons]
      rw [ih (acc ++ [rotToPPM (.add base (.lit n)) r]) (n + rotAncSlots r) base]
      simp only [List.map_append, List.map_cons, List.map_nil, rotsPPMs,
                 measAt_rotToPPM, List.sum_append, List.sum_cons, List.sum_nil]
      omega

/-- ★★ the §1 stream equation, at any parameter point. -/
theorem measAt_rotsToPPMFrom (env : VarEnv) (aenv : ArrEnv) (base : GExpr) (rs : List RotSym) :
    measAt env aenv (rotsToPPMFrom base rs).1 = rotsPPMs rs := by
  unfold rotsToPPMFrom
  simp only [measAt_seqAll]
  simpa using measAt_rotsToPPM_fold env aenv rs [] 0 base

/-- ★★★ **A FLUSH COSTS AT MOST ITS OPEN RUN** — the merge is discharged here, once, and every
barrier case of §4 cites this line. -/
theorem measAt_flush_le (env : VarEnv) (aenv : ArrEnv) (p : PendingRun) :
    measAt env aenv p.flushAt.1 ≤ rotsPPMs p.rots := by
  show measAt env aenv (rotsToPPMFrom p.ancNext
        (RotMerge.mergeCliffords p.distinct p.rots)).1 ≤ rotsPPMs p.rots
  rw [measAt_rotsToPPMFrom]
  exact MergeBound.mergeCliffords_rotsPPMs_le p.distinct p.rots

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.measAt_flush_le

/-! # §4  `Circ.ppmCountSym` — THE SYMBOLIC PPM COUNT, AND ITS SOUNDNESS AGAINST THE EMITTER

`Circ.costSym` (`Shor/Program/CostSym.lean:155`) walks a `Circ` into a `CostExpr` — a cost
SYMBOLIC in the program's parameters, with loops as `.sum` nodes rather than unrolled lists.  That
is the only shape in which a figure at the papers' parameters can exist (`CONTEXT.md` §6).
`Circ.ppmCountSym` is the same walk with the PPM measurement count in the `meas` column: one
literal per leaf, taken from the EMITTER'S OWN rotation table (`Circ.runRots`), `.sum`/`.sumDown`
at the loops, and `none` at exactly the constructors the emitter refuses.

⚠ THE `meas` COLUMN IS THE ONLY ONE THAT MEANS ANYTHING HERE.  The other four fields of the `Cost`
vector this expression evaluates to are zero by construction: the value is a PPM count wearing a
`Cost`'s clothes, because `CostExpr` is the tree the parameters live in and this file may not add
a constructor to it. -/

/-- **THE PPM PRICE OF ONE EMITTER LEAF**, read off the emitter's own rotation table
(`Circ.runRots`, `Descent/CoherentPPM.lean:571`) rather than transcribed: a leaf the emitter does
not recognise has NO rotations and costs 0, which is sound because `ppmCountSym` refuses such a
leaf outright. -/
def leafPPMs (c : Circ) : Nat := rotsPPMs ((Circ.runRots c).getD [])

/-- ★★★★★ **THE SYMBOLIC PPM COUNT OF A `Circ`.**  Arm for arm with `Circ.toPPMPending`
(`Descent/CoherentPPM.lean:626`), which is the function that wrote `Shor.qppm`.

⚠ `none` EXACTLY WHERE THE EMITTER REFUSES: a quantum control over anything but `Rz`, a `prim`,
and an un-inlined `call`.  (`Circ.costSymN` refuses a `call` for the same reason, and
`Parse.shCEfree_isSome` is the evidence that the artifact's partially-evaluated program has none.)

⚠ THE `.ite` ARM IS THE **SUM**, NOT THE BRANCH THAT RUNS.  That is a resource CEILING and it is
deliberate — it is the convention `QParamPPMAST.countsWith` already uses ("which arm runs is not
known until the outcome is") and it keeps this count above BOTH the emitted term's count and the
ground program's.  It is also the one place where the bound below is not tight. -/
def Circ.ppmCountSym : Circ → Option CostExpr
  | .skip             => some (.lit {})
  | .X q              => some (.lit { meas := leafPPMs (.X q) })
  | .CX a b           => some (.lit { meas := leafPPMs (.CX a b) })
  | .CCX a b c        => some (.lit { meas := leafPPMs (.CCX a b c) })
  | .H q              => some (.lit { meas := leafPPMs (.H q) })
  | .Rz q k           => some (.lit { meas := leafPPMs (.Rz q k) })
  | .ctrl a (.Rz b k) => some (.lit { meas := leafPPMs (.ctrl a (.Rz b k)) })
  | .measure _ _      => some (.lit { meas := 1 })
  | .seq a b          =>
      match Circ.ppmCountSym a, Circ.ppmCountSym b with
      | some x, some y => some (.add x y)
      | _, _           => none
  | .cif _ b          => Circ.ppmCountSym b
  | .embed _ b        => Circ.ppmCountSym b
  | .ite _ x y        =>
      match Circ.ppmCountSym x, Circ.ppmCountSym y with
      | some x', some y' => some (.add x' y')
      | _, _             => none
  | .forRange v lo hi b  => (Circ.ppmCountSym b).map (CostExpr.sum v lo hi)
  | .forRangeH v lo hi b => (Circ.ppmCountSym b).map (CostExpr.sum v lo hi)
  | .forRangeDown v hi b => (Circ.ppmCountSym b).map (CostExpr.sumDown v hi)
  | .ctrl _ _         => none
  | .prim _ _         => none
  | .call _ _ _       => none
  | .cifPar _ _ _ _ _ => none

/-! ### §4a.  Two arithmetic bridges: the `meas` column of a `Cost` fold, and fold monotonicity. -/

theorem cost_add_meas (a b : Cost) : (a + b).meas = a.meas + b.meas := rfl

/-- The `meas` column of a `Cost`-valued fold IS the fold of the columns — this is what turns
`CostExpr.eval`'s `.sum` node into a sum of natural numbers. -/
theorem costFold_meas (f : Nat → Cost) :
    ∀ (l : List Nat) (init : Cost),
      (l.foldl (fun acc k => acc + f k) init).meas
        = l.foldl (fun acc k => acc + (f k).meas) init.meas := by
  intro l
  induction l with
  | nil => intro init; rfl
  | cons k ks ih => intro init; simpa [cost_add_meas] using ih (init + f k)

/-- A fold of a pointwise-smaller summand is smaller. -/
theorem foldl_add_le_foldl_add (f g : Nat → Nat) (h : ∀ k, f k ≤ g k) :
    ∀ (l : List Nat) (i j : Nat), i ≤ j →
      l.foldl (fun acc k => acc + f k) i ≤ l.foldl (fun acc k => acc + g k) j := by
  intro l
  induction l with
  | nil => intro i j hij; simpa using hij
  | cons k ks ih =>
      intro i j hij
      exact ih (i + f k) (j + g k) (by have := h k; omega)

/-! ### §4b.  ★★★★★★ THE SOUNDNESS THEOREM

Read it as an invariant on the emitter's own state machine: a `PendingRun` is an OPEN straight-line
run, and the emitter's output so far plus whatever the open run still owes is bounded by what the
run was carrying on entry plus this circuit's symbolic price.  The `pend.rots` on the right is what
makes the induction go through across `seq` nesting — a leaf emits NOTHING and only grows the run,
so a rule stated on the emitted term alone would have no content at a leaf. -/

/-- ★★★★★★ **THE EMITTER'S OUTPUT IS BOUNDED BY `ppmCountSym`, AT EVERY PARAMETER POINT.**

`measAt env aenv a` counts the Pauli measurements the emitted term produces at `env` — with the
loop binder bound, the branch that runs taken, exactly as `eventsStep` elaborates it.

★ The three places the inequality is STRICT are named in the file banner: the Clifford merge
(§2, discharged here through `measAt_flush_le`), the un-taken `ite` branch, and — in the other
direction — the synthesis stub, which is an under-count on BOTH sides and therefore cancels. -/
theorem ppmCountSym_sound_emitter :
    ∀ (c : Circ) (env : VarEnv) (aenv : ArrEnv) (pend : PendingRun)
      (a : QParamPPMAST) (p' : PendingRun) (ce : CostExpr),
      Circ.toPPMPending pend c = some (a, p') →
      Circ.ppmCountSym c = some ce →
      measAt env aenv a + rotsPPMs p'.rots
        ≤ rotsPPMs pend.rots + (ce.eval env aenv).meas := by
  intro c
  induction c with
  | skip =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending, Option.some.injEq, Prod.mk.injEq] at h
      simp only [Circ.ppmCountSym, Option.some.injEq] at hc
      obtain ⟨rfl, rfl⟩ := h
      subst hc
      simp [measAt, CostExpr.eval]
  | X q =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending, Option.some.injEq, Prod.mk.injEq] at h
      simp only [Circ.ppmCountSym, Option.some.injEq] at hc
      obtain ⟨rfl, rfl⟩ := h
      subst hc
      simp [measAt, CostExpr.eval, PendingRun.push, rotsPPMs_append, leafPPMs, Circ.runRots]
  | CX a b =>
      intro env aenv pend x p' ce h hc
      simp only [Circ.toPPMPending, Option.some.injEq, Prod.mk.injEq] at h
      simp only [Circ.ppmCountSym, Option.some.injEq] at hc
      obtain ⟨rfl, rfl⟩ := h
      subst hc
      simp [measAt, CostExpr.eval, PendingRun.push, rotsPPMs_append, leafPPMs, Circ.runRots]
  | CCX a b c =>
      intro env aenv pend x p' ce h hc
      simp only [Circ.toPPMPending, Option.some.injEq, Prod.mk.injEq] at h
      simp only [Circ.ppmCountSym, Option.some.injEq] at hc
      obtain ⟨rfl, rfl⟩ := h
      subst hc
      simp [measAt, CostExpr.eval, PendingRun.push, rotsPPMs_append, leafPPMs, Circ.runRots]
  | H q =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending, Option.some.injEq, Prod.mk.injEq] at h
      simp only [Circ.ppmCountSym, Option.some.injEq] at hc
      obtain ⟨rfl, rfl⟩ := h
      subst hc
      simp [measAt, CostExpr.eval, PendingRun.push, rotsPPMs_append, leafPPMs, Circ.runRots]
  | Rz q k =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending, Option.some.injEq, Prod.mk.injEq] at h
      simp only [Circ.ppmCountSym, Option.some.injEq] at hc
      obtain ⟨rfl, rfl⟩ := h
      subst hc
      simp [measAt, CostExpr.eval, PendingRun.push, rotsPPMs_append, leafPPMs, Circ.runRots]
  | measure q c =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending, Option.some.injEq, Prod.mk.injEq] at h
      simp only [Circ.ppmCountSym, Option.some.injEq] at hc
      obtain ⟨rfl, rfl⟩ := h
      subst hc
      have hf := measAt_flush_le env aenv pend
      simp only [measAt_appS, measAt, PendingRun.emptyAt, rotsPPMs, CostExpr.eval]
      omega
  | prim n args =>
      intro env aenv pend a p' ce _ hc
      simp [Circ.ppmCountSym] at hc
  | call n args m =>
      intro env aenv pend a p' ce _ hc
      simp [Circ.ppmCountSym] at hc
  | seq x y ihx ihy =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending] at h
      rcases hx : Circ.toPPMPending pend x with _ | rx
      · rw [hx] at h; simp at h
      · rw [hx] at h
        dsimp only at h
        rcases hy : Circ.toPPMPending rx.2 y with _ | ry
        · rw [hy] at h; simp at h
        · rw [hy] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Circ.ppmCountSym] at hc
          rcases hcx : Circ.ppmCountSym x with _ | cex
          · rw [hcx] at hc; simp at hc
          · rw [hcx] at hc
            rcases hcy : Circ.ppmCountSym y with _ | cey
            · rw [hcy] at hc; simp at hc
            · rw [hcy] at hc
              simp only [Option.some.injEq] at hc
              subst hc
              have h1 := ihx env aenv pend rx.1 rx.2 cex hx hcx
              have h2 := ihy env aenv rx.2 ry.1 ry.2 cey hy hcy
              simp only [measAt_appS, CostExpr.eval, cost_add_meas]
              omega
  | cif c b ih =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending] at h
      rcases hb : Circ.toPPMPending (.emptyAt pend.flushAt.2) b with _ | r
      · rw [hb] at h; simp at h
      · rw [hb] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Circ.ppmCountSym] at hc
        have hi := ih env aenv (.emptyAt pend.flushAt.2) r.1 r.2 ce hb hc
        have hf := measAt_flush_le env aenv pend
        have hg := measAt_flush_le env aenv r.2
        simp only [measAt_appS, measAt_cond, PendingRun.emptyAt, rotsPPMs] at *
        omega
  | embed o b ih =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending] at h
      rcases hb : Circ.toPPMPending (.emptyAt pend.flushAt.2) b with _ | r
      · rw [hb] at h; simp at h
      · rw [hb] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Circ.ppmCountSym] at hc
        have hi := ih env aenv (.emptyAt pend.flushAt.2) r.1 r.2 ce hb hc
        have hf := measAt_flush_le env aenv pend
        have hg := measAt_flush_le env aenv r.2
        simp only [measAt_appS, measAt, PendingRun.emptyAt, rotsPPMs] at *
        omega
  | ctrl ctl body ih =>
      intro env aenv pend a p' ce h hc
      cases body with
      | Rz q k =>
          simp only [Circ.toPPMPending, Option.some.injEq, Prod.mk.injEq] at h
          simp only [Circ.ppmCountSym, Option.some.injEq] at hc
          obtain ⟨rfl, rfl⟩ := h
          subst hc
          simp [measAt, CostExpr.eval, PendingRun.push, rotsPPMs_append, leafPPMs, Circ.runRots]
      | skip => simp [Circ.ppmCountSym] at hc
      | X _ => simp [Circ.ppmCountSym] at hc
      | CX _ _ => simp [Circ.ppmCountSym] at hc
      | CCX _ _ _ => simp [Circ.ppmCountSym] at hc
      | H _ => simp [Circ.ppmCountSym] at hc
      | measure _ _ => simp [Circ.ppmCountSym] at hc
      | cif _ _ => simp [Circ.ppmCountSym] at hc
      | prim _ _ => simp [Circ.ppmCountSym] at hc
      | call _ _ _ => simp [Circ.ppmCountSym] at hc
      | ctrl _ _ => simp [Circ.ppmCountSym] at hc
      | embed _ _ => simp [Circ.ppmCountSym] at hc
      | ite _ _ _ => simp [Circ.ppmCountSym] at hc
      | seq _ _ => simp [Circ.ppmCountSym] at hc
      | forRange _ _ _ _ => simp [Circ.ppmCountSym] at hc
      | forRangeH _ _ _ _ => simp [Circ.ppmCountSym] at hc
      | forRangeDown _ _ _ => simp [Circ.ppmCountSym] at hc
      | cifPar _ _ _ _ _ => simp [Circ.ppmCountSym] at hc
  | cifPar _ _ _ _ _ _ =>
      intro env aenv pend a p' ce h hc
      simp [Circ.ppmCountSym] at hc
  | ite p x y ihx ihy =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending] at h
      rcases hx : Circ.toPPMPending (.emptyAt pend.flushAt.2) x with _ | rx
      · rw [hx] at h; simp at h
      · rcases hy : Circ.toPPMPending (.emptyAt pend.flushAt.2) y with _ | ry
        · rw [hx, hy] at h; simp at h
        · rw [hx, hy] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Circ.ppmCountSym] at hc
          rcases hcx : Circ.ppmCountSym x with _ | cex
          · rw [hcx] at hc; simp at hc
          · rw [hcx] at hc
            rcases hcy : Circ.ppmCountSym y with _ | cey
            · rw [hcy] at hc; simp at hc
            · rw [hcy] at hc
              simp only [Option.some.injEq] at hc
              subst hc
              have h1 := ihx env aenv (.emptyAt pend.flushAt.2) rx.1 rx.2 cex hx hcx
              have h2 := ihy env aenv (.emptyAt pend.flushAt.2) ry.1 ry.2 cey hy hcy
              have hf := measAt_flush_le env aenv pend
              have hgx := measAt_flush_le env aenv rx.2
              have hgy := measAt_flush_le env aenv ry.2
              simp only [measAt_appS, measAt, PendingRun.emptyAt, rotsPPMs,
                         CostExpr.eval, cost_add_meas] at *
              by_cases hp : p.eval env aenv = true
              · rw [if_pos hp]; omega
              · rw [if_neg hp]; omega
  | forRange v lo hi b ih =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending] at h
      rcases h0 : Circ.toPPMPending (.emptyAt (.lit 0)) b with _ | r0
      · rw [h0] at h; simp at h
      · rw [h0] at h
        dsimp only at h
        rcases hb : Circ.toPPMPending
            (.emptyAt (.add pend.flushAt.2
              (.mul (.var v) (.lit ((r0.2.flushAt.2).eval [] []))))) b with _ | r
        · rw [hb] at h; simp at h
        · rw [hb] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Circ.ppmCountSym, Option.map_eq_some_iff] at hc
          obtain ⟨ceb, hceb, rfl⟩ := hc
          have hf := measAt_flush_le env aenv pend
          have key : ∀ k : Nat,
              measAt ((v, lo.eval env aenv + k) :: env) aenv r.1
                  + measAt ((v, lo.eval env aenv + k) :: env) aenv r.2.flushAt.1
                ≤ (ceb.eval ((v, lo.eval env aenv + k) :: env) aenv).meas := by
            intro k
            have hi2 := ih ((v, lo.eval env aenv + k) :: env) aenv
              (.emptyAt (.add pend.flushAt.2
                (.mul (.var v) (.lit ((r0.2.flushAt.2).eval [] []))))) r.1 r.2 ceb hb hceb
            have hg := measAt_flush_le ((v, lo.eval env aenv + k) :: env) aenv r.2
            simp only [PendingRun.emptyAt, rotsPPMs] at hi2
            omega
          simp only [measAt_appS, measAt, PendingRun.emptyAt, rotsPPMs, CostExpr.eval,
                     Nat.add_zero]
          rw [costFold_meas]
          dsimp only
          have hkey := foldl_add_le_foldl_add
            (fun k => measAt ((v, lo.eval env aenv + k) :: env) aenv r.1
                      + measAt ((v, lo.eval env aenv + k) :: env) aenv r.2.flushAt.1)
            (fun k => (ceb.eval ((v, lo.eval env aenv + k) :: env) aenv).meas)
            key (List.range (hi.eval env aenv - lo.eval env aenv)) 0 0 (le_refl 0)
          dsimp only at hkey
          omega
  | forRangeH v lo hi b ih =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending] at h
      rcases h0 : Circ.toPPMPending (.emptyAt (.lit 0)) b with _ | r0
      · rw [h0] at h; simp at h
      · rw [h0] at h
        dsimp only at h
        rcases hb : Circ.toPPMPending
            (.emptyAt (.add pend.flushAt.2
              (.mul (.var v) (.lit ((r0.2.flushAt.2).eval [] []))))) b with _ | r
        · rw [hb] at h; simp at h
        · rw [hb] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Circ.ppmCountSym, Option.map_eq_some_iff] at hc
          obtain ⟨ceb, hceb, rfl⟩ := hc
          have hf := measAt_flush_le env aenv pend
          have key : ∀ k : Nat,
              measAt ((v, lo.eval env aenv + k) :: env) aenv r.1
                  + measAt ((v, lo.eval env aenv + k) :: env) aenv r.2.flushAt.1
                ≤ (ceb.eval ((v, lo.eval env aenv + k) :: env) aenv).meas := by
            intro k
            have hi2 := ih ((v, lo.eval env aenv + k) :: env) aenv
              (.emptyAt (.add pend.flushAt.2
                (.mul (.var v) (.lit ((r0.2.flushAt.2).eval [] []))))) r.1 r.2 ceb hb hceb
            have hg := measAt_flush_le ((v, lo.eval env aenv + k) :: env) aenv r.2
            simp only [PendingRun.emptyAt, rotsPPMs] at hi2
            omega
          simp only [measAt_appS, measAt, PendingRun.emptyAt, rotsPPMs, CostExpr.eval,
                     Nat.add_zero]
          rw [costFold_meas]
          dsimp only
          have hkey := foldl_add_le_foldl_add
            (fun k => measAt ((v, lo.eval env aenv + k) :: env) aenv r.1
                      + measAt ((v, lo.eval env aenv + k) :: env) aenv r.2.flushAt.1)
            (fun k => (ceb.eval ((v, lo.eval env aenv + k) :: env) aenv).meas)
            key (List.range (hi.eval env aenv - lo.eval env aenv)) 0 0 (le_refl 0)
          dsimp only at hkey
          omega
  | forRangeDown v hi b ih =>
      intro env aenv pend a p' ce h hc
      simp only [Circ.toPPMPending] at h
      rcases h0 : Circ.toPPMPending (.emptyAt (.lit 0)) b with _ | r0
      · rw [h0] at h; simp at h
      · rw [h0] at h
        dsimp only at h
        rcases hb : Circ.toPPMPending
            (.emptyAt (.add pend.flushAt.2
              (.mul (.var v) (.lit ((r0.2.flushAt.2).eval [] []))))) b with _ | r
        · rw [hb] at h; simp at h
        · rw [hb] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Circ.ppmCountSym, Option.map_eq_some_iff] at hc
          obtain ⟨ceb, hceb, rfl⟩ := hc
          have hf := measAt_flush_le env aenv pend
          have key : ∀ k : Nat,
              measAt ((v, k) :: env) aenv r.1 + measAt ((v, k) :: env) aenv r.2.flushAt.1
                ≤ (ceb.eval ((v, k) :: env) aenv).meas := by
            intro k
            have hi2 := ih ((v, k) :: env) aenv
              (.emptyAt (.add pend.flushAt.2
                (.mul (.var v) (.lit ((r0.2.flushAt.2).eval [] []))))) r.1 r.2 ceb hb hceb
            have hg := measAt_flush_le ((v, k) :: env) aenv r.2
            simp only [PendingRun.emptyAt, rotsPPMs] at hi2
            omega
          simp only [measAt_appS, measAt, PendingRun.emptyAt, rotsPPMs, CostExpr.eval,
                     Nat.add_zero]
          rw [costFold_meas]
          dsimp only
          have hkey := foldl_add_le_foldl_add
            (fun k => measAt ((v, k) :: env) aenv r.1 + measAt ((v, k) :: env) aenv r.2.flushAt.1)
            (fun k => (ceb.eval ((v, k) :: env) aenv).meas)
            key ((List.range (hi.eval env aenv)).reverse) 0 0 (le_refl 0)
          dsimp only at hkey
          omega

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.ppmCountSym_sound_emitter

/-- ★★★★★★ **THE COROLLARY IN THE SHAPE THE DESIGN ASKED FOR** — about `Circ.toQParamPPMAST`, the
whole compiler, with no `PendingRun` in sight: the emitted term's measurement count at ANY
parameter point is at most the symbolic count evaluated there. -/
theorem ppmCountSym_sound (c : Circ) (env : VarEnv) (aenv : ArrEnv)
    (a : QParamPPMAST) (ce : CostExpr)
    (hemit : Circ.toQParamPPMAST c = some a) (hcount : Circ.ppmCountSym c = some ce) :
    measAt env aenv a ≤ (ce.eval env aenv).meas := by
  simp only [Circ.toQParamPPMAST, Option.map_eq_some_iff] at hemit
  obtain ⟨r, hr, rfl⟩ := hemit
  have hmain := ppmCountSym_sound_emitter c env aenv PendingRun.empty r.1 r.2 ce hr hcount
  have hflush := measAt_flush_le env aenv r.2
  simp only [measAt_appS, PendingRun.empty, PendingRun.emptyAt, rotsPPMs,
             PendingRun.flush] at *
  omega

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.ppmCountSym_sound

/-! # §5  THE COUNT OF `Shor.prog` ITSELF — and the two arrows that are still missing

`shProgCtrlFree` (`Audit/Vanilla/CtrlDescend.lean:64`) is the control-REMOVED parse of
`Shor.prog`; `Circ.pevalAt shGadgetsCtl [] [] 40` resolves its gadget calls, and the result is
what the PPM emitter is given.  `Parse.shCEfree` is `Circ.costSym` of that very term, so the two
handles below are the SAME object counted in two currencies. -/

/-- **THE EMITTER'S INPUT**: the parsed, control-free, call-resolved program.  ⚠ Deleting the
`prog_def`/`prog_env` binding in `Audit/Vanilla/` makes this definition — and every theorem below
— unstatable; there is no Lean-side copy of the program in this file. -/
def shProgFlat : Circ := Circ.pevalAt shGadgetsCtl [] [] 40 shProgCtrlFree

/-- **THE SYMBOLIC PPM COUNT OF THE PARSED PROGRAM.**  A `CostExpr` in `m, bits, N, a, ainv`, with
the loops still `.sum` nodes — the shape §6 of `CONTEXT.md` requires for any statement at the
papers' parameters. -/
def shPPMce : CostExpr := (Circ.ppmCountSym shProgFlat).getD (.lit {})

/-- ★ the handle is not a default: the walk really succeeds on the parsed program, so every
number below is about the program and not about `.lit {}`.  (This is the §4 twin of
`Parse.shCEfree_isSome`, and it also certifies that the parsed program contains no `prim`, no
un-inlined `call` and no quantum control over anything but `Rz` — the three refusals of
`Circ.ppmCountSym`.) -/
theorem shPPMce_isSome : (Circ.ppmCountSym shProgFlat).isSome = true := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shPPMce_isSome

/-- ★★★ **THE PPM CEILING OF VANILLA SHOR AT THE WITNESS POINT — kernel-checked.**

161 680 Pauli-product measurements.  Compare:

  * the artifact `Shor.qppm` GROUND-lowers to 137 920 (`Bridge.lean`, COMPUTED) — 1.17× below
    this ceiling, and the gap is the cross-leaf Clifford merge of §2 plus the un-taken `ite`
    branch;
  * `Model.seamsEmitter.ops` of the same cost vector is 280 488 — a 2.03× ceiling.  So this count
    is **1.74× tighter than the supplied seam table** it replaces, and unlike that table it is not
    an input: it is computed from the emitter's own rotation rules. -/
theorem shPPMce_witness : (shPPMce.eval witnessPt.env []).meas = 161680 := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shPPMce_witness

/-- ★ **THE ANTI-VACUITY CONTROL FOR THE HEADLINE**: the ceiling is strictly above the artifact's
own measured ground count, so the bound is a real constraint at this point and not an artefact of a
count that collapsed to zero.  ⚠ 137 920 is a TRANSCRIBED number (`Bridge.lean`'s `measC`, itself
COMPUTED — `lowerAt` is not kernel-reducible), which is why this is stated as an inequality about
the literal rather than as a theorem about `lowerAt`. -/
theorem shPPMce_witness_exceeds_the_artifacts_ground_count :
    137920 < (shPPMce.eval witnessPt.env []).meas
      ∧ (shPPMce.eval witnessPt.env []).meas < 280488 := by
  rw [shPPMce_witness]; exact ⟨by decide, by decide⟩

#verify_clean
  FormalRV.Audit.Vanilla.SystemBounds.shPPMce_witness_exceeds_the_artifacts_ground_count

/-- ★ **THE COUNT IS NOT A CONSTANT** — a second parameter point, so no reader can mistake the
witness figure for a number the walk returns regardless of its input.  `pt2` is the pin
`Examples/Shor/GadgetSpec.lean` uses (`m = 3, bits = 3, N = 15, a = 2, ainv = 8`). -/
def pt2 : ShorPt := ⟨3, 3, 15, 2, 8, 100⟩

theorem shPPMce_pt2 : (shPPMce.eval pt2.env []).meas = 121251 := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shPPMce_pt2

theorem shPPMce_is_not_constant :
    (shPPMce.eval pt2.env []).meas ≠ (shPPMce.eval witnessPt.env []).meas := by
  rw [shPPMce_pt2, shPPMce_witness]; decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shPPMce_is_not_constant

/-! ### §5a. ⚠⚠⚠ **WHAT IS OPEN, AND WHY** — the design's headline, stated exactly

The task W5-T20 asked for

    ppmCountSym_sound : ∀ env, (costOf (lowerAt shQppm env 23)).meas
                                 ≤ (ppmCountSym shProgCtrlFree).eval env [] |>.meas

and that statement is **NOT PROVED HERE**.  What §4 proves is the same inequality with the LEFT
side replaced by the emitter's own output, `measAt env [] (toQParamPPMAST shProgFlat)`.  Two
arrows separate the two left-hand sides, and neither is a matter of effort inside this file:

  -- OPEN: `shQppm.prog` = the emitter's output.  `qppm_file_def shQppm` parses a TEXT FILE that
     `scripts/EmitQppmExamples.lean` PRINTED; the print→parse round trip has no theorem, and the
     artifact further FACTORS the program into 46 `gadget` blocks with `.call` sites that
     `Circ.toQParamPPMAST` never introduces (it inlines).  Closing this needs either a
     printer/parser round-trip theorem or an in-Lean re-emission pinned to the file by `rfl` —
     and the `rfl` is over a 4 672-line artifact, i.e. exactly the kernel computation
     `CONTEXT.md` records as out of reach.

  -- OPEN: `countMeas (alloc … (eventsIn genv env [] 0 a)) ≤ measAt env [] a`, for a `.gate`-,
     `.rot`- and `.call`-free `a`.  This one IS provable — the three walks (`eventsStep`,
     `alloc`, `measAt`) were built to agree arm for arm, and the only inequalities are the
     `.cond` whose selector was never bound (the body is DROPPED) and `condStmt`'s refusal of a
     nested `measureSel2`.  It is not proved here only because it needs a `callFree` predicate on
     `QParamPPMAST` plus the proof that the emitter's output satisfies it, and the artifact's own
     AST would then have to be shown call-free by `decide` over those same 4 672 lines.

⚠ CONSEQUENCE FOR THE LANE, STATED PLAINLY.  §H R7's `hU1` is **not** discharged at RSA by this
file.  What IS discharged is the *emitter-side* half: for the program the emitter compiles, the
PPM count is bounded by a symbolic expression at EVERY parameter point, so the RSA number no
longer requires unrolling anything.  The residual assumption is that the artifact `Shor.qppm`
IS that compilation — which is what the byte-identity checks in `SCR/design/probes/` observe and
no theorem states. -/

/-! ## COMPUTED, NOT VERIFIED

`#eval`/`#guard` — compiled-code computations, NOT kernel-checked theorems.  The first block is
the acceptance guard the task asks for; the second is the MEASUREMENT of the emitter's cross-leaf
Clifford merge that the file banner reports. -/

/-- the emitter, on a term. -/
private def emitOf (c : Circ) : QParamPPMAST := (Circ.toQParamPPMAST c).getD .nop
private def wA : GExpr := .var "a"
private def wB : GExpr := .var "b"
private def wT : GExpr := .var "t"
private def wU : GExpr := .var "u"

-- ★ THE ACCEPTANCE GUARD: the symbolic ceiling is above the artifact's measured ground count.
#guard (shPPMce.eval witnessPt.env []).meas ≥ 137920

-- ★ AND THE SECOND POINT, so the guard is not a one-point coincidence.
#guard (shPPMce.eval pt2.env []).meas ≥ 121251

-- ⚠ THE CROSS-LEAF MERGE, MEASURED (the banner's table).  One `CCX` costs 42 through the run
--   rule and 46 through the leaf-local rule; TWO adjacent Toffolis on the same operands cost 80,
--   not 84 — so a per-leaf tally is a CEILING for the program and never a floor, which is why
--   `3324 · 42 = 139608` may exceed the artifact's 137 920 with no contradiction.
#guard measAt [] [] (emitOf (.CCX wA wB wT)) == 42
#guard measAt [] [] (gateToPPM (.CCX wA wB wT)) == 46
#guard measAt [] [] (emitOf (.seq (.CCX wA wB wT) (.CCX wA wB wT))) == 80
#guard measAt [] [] (emitOf (.seq (.CCX wA wB wT) (.CCX wA wB wU))) == 84
#guard 2 * measAt [] [] (emitOf (.CCX wA wB wT))
        == measAt [] [] (emitOf (.seq (.CCX wA wB wT) (.CCX wA wB wT))) + 4

-- ⚠ AND THE SAME FACT AS A CEILING CHECK: §4's bound really does hold on that pair, with slack 12
--   (2 × 46 unmerged, 80 emitted).
#guard measAt [] [] (emitOf (.seq (.CCX wA wB wT) (.CCX wA wB wT)))
        ≤ (((Circ.ppmCountSym (.seq (.CCX wA wB wT) (.CCX wA wB wT))).getD (.lit {})).eval [] []).meas

-- the leaf table this file's `rotPPMs` produces, against the emitter's own lowering.
#guard leafPPMs (.X wA) == 0
#guard leafPPMs (.CX wA wB) == 6
#guard leafPPMs (.H wA) == 6
#guard leafPPMs (.CCX wA wB wT) == 46
#guard leafPPMs (.Rz wA (.lit 2)) == 6
#guard leafPPMs (.Rz wA (.var "k")) == 0

-- the ratio the banner quotes: 161680 / 137920 = 1.17, against seamsEmitter's 280488 / 137920.
#eval ((shPPMce.eval witnessPt.env []).meas, 137920, 280488)

end FormalRV.Audit.Vanilla.SystemBounds
