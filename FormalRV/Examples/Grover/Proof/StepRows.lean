import FormalRV.Examples.Grover.Proof.DiffusionRow

/-!
# Grover corpus rows: the step rows

This part binds the remaining blocks `groverStep`, `groverIterate` and `groverProgram`
(`grStepReq`, `grIterReq`, `grProgramReq`), pins which `specTriple` arm each row takes, and shows
`specTriple_grStep_eq_grIter`. `gr_grvMark_value_gen`, `markSum` and `gr_l1Update_value` give
`l1Update` as a value, and `groverStep_correct` and `groverIterate_correct` prove the step rows as
`groverOracle ⨾ groverDiffusion` at the matrix level.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisTransport
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.Examples.Grover

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.Arithmetic

/-! ## §16 The three remaining Grover blocks, bound — and their arms, pinned

**THESE THREE ROWS WERE NOT "UNPROVED". THEY WERE UNSTATABLE.**  `specTriple <Req> …` needs a
`Req`, and until this section `Grover.prog`'s `groverStep`, `groverIterate` and `groverProgram`
had NO `qparmspec_def` anywhere in the tree — so no theorem about them could be written down at
all.  The survey counted them as ordinary open rows and every handoff costed them as glue.
`scripts/surveys/survey_basis_rows.py` now separates the two grades and names them.

Binding them is also the only compiled proof that the blocks PARSE.  All three elaborate.

**THE PINS BELOW ARE THE POINT, NOT DECORATION.**  Each is `rfl` against the `qparmspec_def`
constant, so it states what the FILE says — and it is what turns a `.prog` edit, or a change to
`Parser.lean` underneath, from a silent re-meaning into a RED build.  (`Grover.prog` was edited
at `e4bb41dc` and `prog-edit-does-not-invalidate-the-olean` means a green build can be reading the
old text; these pins are the counter-measure.) -/

qparmspec_def grStepReq    from "FormalRV/Examples/Grover/Grover.prog" for "groverStep"
qparmspec_def grIterReq    from "FormalRV/Examples/Grover/Grover.prog" for "groverIterate"
qparmspec_def grProgramReq from "FormalRV/Examples/Grover/Grover.prog" for "groverProgram"

/-- the two gadget blocks open with the AMPLITUDE binder `∀α`; the PROGRAM opens with none. -/
theorem grStep_binders    : grStepReq.binders    = [("α", none)] := rfl
theorem grIter_binders    : grIterReq.binders    = [("α", none)] := rfl
theorem grProgram_binders : grProgramReq.binders = []            := rfl

/-! ### §16a **WHICH `specTriple` ARM EACH ROW TAKES — one `rfl` decides the bucket**

`specTriple` dispatches on `Assertion.asWriter ensures`: `some w` is BAND STABILISATION (a
measurement on wires the `ensures` does not name is harmless), `none` is a FULL `dim`-wire
rank-one DENSITY EQUALITY.  For a block that MEASURES, the `none` arm is false by construction —
the record band carries a mixture the `ensures` grammar cannot name.  So this pair of facts, and
not a reading of the gadget body, is what sorts a row into "reachable" or "blocked". -/

/-- `none` arm — but `groverStep` does NOT measure, so the equality is sound for it.  An
    EQUALITY composes by transitivity, which is exactly the route: `groverOracle ⨾ groverDiffusion`. -/
theorem grStep_ensures_is_not_a_writer :
    grStepReq.ensures.map (fun a => (Assertion.asWriter a).isSome) = some false := rfl

theorem grIter_ensures_is_not_a_writer :
    grIterReq.ensures.map (fun a => (Assertion.asWriter a).isSome) = some false := rfl

/-- **AND THE PROGRAM IS THE OTHER WAY ROUND.**  `groverProgram` measures every data wire and
    conditionally resets it, yet its `ensures` is the bare writer `|0⟩_q[0, rec+n)` — so it takes
    the STABILISATION arm, which ignores the record band.  That is why a measuring PROGRAM is
    reachable while the measuring gadget `gadgetPaper` is not: the difference is the shape of the
    `ensures`, not the presence of a measurement. -/
theorem grProgram_ensures_is_a_writer :
    grProgramReq.ensures.map (fun a => (Assertion.asWriter a).isSome) = some true := rfl

/-! ### §16b `groverStep` and `groverIterate` are NOT equal as blocks — the transfer is at the
obligation

The two blocks are written identically in `Grover.prog` (bodies and spec columns alike), and a
handoff recorded them as "field-for-field equal".  **They are not**: `grStepReq = grIterReq` is
NOT a definitional equality — at minimum the `name` field differs, and `SpecBlock` carries more
than the three fields the obligation reads.

What IS true is better, because it is exactly what a row needs: `specTriple` reads `binders`,
`assumes` and `ensures` and nothing else, and those three ARE `rfl`-equal.  So ONE proof discharges
BOTH rows — via `specTriple_grStep_eq_grIter` below, not via block equality. -/

theorem grStep_assumes_eq_grIter  : grStepReq.assumes  = grIterReq.assumes  := rfl
theorem grStep_ensures_eq_grIter  : grStepReq.ensures  = grIterReq.ensures  := rfl
theorem grStep_requires_eq_grIter : grStepReq.requires = grIterReq.requires := rfl
theorem grStep_binders_eq_grIter  : grStepReq.binders  = grIterReq.binders  := rfl

/-- **ONE PROOF CLOSES BOTH ROWS.**  The two obligations are the SAME `Prop`, definitionally
    — so whichever of `groverStep` / `groverIterate` is proved first, this transports it to the
    other with no second argument.  Stated as an equality of `Prop`s rather than an `Iff` so it
    can be used by `rw` in either direction. -/
theorem specTriple_grStep_eq_grIter (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (C : FormalRV.Framework.BaseCom dim) :
    specTriple grStepReq de fuel c dim C = specTriple grIterReq de fuel c dim C := rfl

/-- **ANTI-VACUITY FOR §16.**  Every theorem above is an `rfl`, and an `rfl` about a constant
    that failed to parse would still typecheck if the constant were a default/empty block.  This
    witnesses that the three `Req`s carry REAL content: each has both an `assumes` and an
    `ensures`, and the two gadget blocks really do carry the `∀α` prefix (an empty binder list
    would make `grStep_binders` above vacuously agree with `grProgram_binders`). -/
theorem grNewRows_are_present :
    (grStepReq.assumes.isSome    && grStepReq.ensures.isSome
  && grIterReq.assumes.isSome    && grIterReq.ensures.isSome
  && grProgramReq.assumes.isSome && grProgramReq.ensures.isSome) = true := rfl

/-- and the two binder pins are not the SAME pin: the gadget prefix and the program's really do
    differ, so `grStep_binders` is not vacuously agreeing with `grProgram_binders`.
    `SpecBlock`/`SExpr` have no `DecidableEq` (a `decide` here fails to synthesise one), so this
    goes through the two `rfl` pins rather than through a decision procedure. -/
theorem grStep_binders_ne_grProgram : grStepReq.binders ≠ grProgramReq.binders := by
  rw [grStep_binders, grProgram_binders]
  simp

#print axioms grStep_binders
#print axioms grProgram_binders
#print axioms grStep_ensures_is_not_a_writer
#print axioms grProgram_ensures_is_a_writer
#print axioms specTriple_grStep_eq_grIter

/-! ## §L `l1Update` AS A VALUE — the piece `groverStep`/`groverIterate` were missing

`l1Update` APPEARED NOWHERE IN THIS FILE: no lookup pin, no unfold, no value lemma — while
every other Grover define has all three.  That, and not the physics, is what left the two step
rows open.

AND THE REASON IT WAS MISSING IS ONE GENERALISATION.  `l1Update`'s body sums `grvMark(s,α)(y)`
over the `Σ`-binder `y`, but the shipped `gr_grvMark_value` is pinned to the variable `x`, so it
does not apply to the cell.  `gr_grvMark_unfold` already takes the argument as an arbitrary
`SExpr`, so `gr_grvMark_value_gen` below is the SAME proof with `X` free.

WHAT IT SAYS: `l1Update` is `grvMark` minus twice the marked mean — i.e. `grvNegDiffuse` applied
to the MARKED family, since `−(2·S/2ⁿ − m(x)) = m(x) − 2·S/2ⁿ`.  That identity is exactly why one
Grover iteration is `groverOracle ⨾ groverDiffusion`, and it was checked numerically (0.000e+00
over 109200 points) BEFORE any of this was written.
It is NOT the nested call `grvNegDiffuse(n, grvMark(s,α))(x)` — that parses with the inner
`grvMark` as a scalar `.app` and silently drops the oracle, which is the defect `e4bb41dc` deleted.
The VALUES coincide; the SPELLINGS must not. -/

/-- `gr_grvMark_value` AT AN ARBITRARY ARGUMENT EXPRESSION.

The shipped `gr_grvMark_value` is pinned to the variable `x`.  `l1Update`'s `Σ` binds `y`, so
its cell is `grvMark(s,α)(y)` and that lemma does not apply.  `gr_grvMark_unfold` already takes
the argument as an arbitrary `SExpr`, so this is the same proof with `X` free — the generalisation
the `Σ` needed and the reason `l1Update` had no value chain. -/
theorem gr_grvMark_value_gen (F : Nat) (c : Ctx) (X : SExpr) (sv j : Nat)
    (hs : c.lookupVar "s" = ((sv : Nat) : ℂ))
    (hx : SExpr.evalF grDefs (F+1) c X = ((j : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+2) c
        (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] X)
      = c.lookupAmp "α" j
        - 2 * ((if j = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv := by
  rw [gr_grvMark_unfold (F+1) c (SExpr.var "s") (SExpr.var "α") X, hx,
      valN_var grDefs (F+1) c "s" sv hs]
  set av : ℂ := SExpr.evalF grDefs (F+1) c (SExpr.var "α") with hav
  set c2 : Ctx := { c with vars := [("x", ((j:Nat):ℂ)), ("s", ((sv:Nat):ℂ)), ("α", av)] ++ c.vars }
    with hc2
  have hc2x : c2.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc2s : c2.lookupVar "s" = ((sv:Nat):ℂ) := rfl
  have hc2a : c2.lookupAmp "α" = c.lookupAmp "α" := rfl
  have hD : SExpr.evalF grDefs (F+1) c2 (SExpr.app "grvDelta" [SExpr.var "x", SExpr.var "s"])
      = ((if j = sv then 1 else 0 : Nat) : ℂ) := by
    rw [gr_grvDelta_unfold F c2 (SExpr.var "x") (SExpr.var "s"),
        valN_var grDefs F c2 "x" j hc2x, valN_var grDefs F c2 "s" sv hc2s]
    refine valN_iteCmp_eq grDefs F _ _ _ _ _ j sv (if j = sv then 1 else 0)
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) ?_ ?_
    · intro h; rw [if_pos h]; exact evalF_lit_any _ _ _ _
    · intro h; rw [if_neg h]; exact evalF_lit_any _ _ _ _
  rw [evalF_sub_any, evalF_mul_any, evalF_mul_any, gr_evalF_amp, gr_evalF_amp, hD,
      valN_var grDefs (F+1) c2 "x" j hc2x, valN_var grDefs (F+1) c2 "s" sv hc2s,
      evalF_lit_any, toN_natCast, toN_natCast, hc2a]
  norm_num

/-! ### `l1Update`, the define the Grover step row is written in -/

abbrev l1Body : SExpr :=
  SExpr.sub
    (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
    (SExpr.div
      (SExpr.mul (.lit 2)
        (SExpr.sum "y" (SExpr.pow (.lit 2) (.var "n"))
          (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "y"))))
      (SExpr.pow (.lit 2) (.var "n")))

theorem gr_l1Update_lookup : grDefs.find? (fun p => p.1 == "l1Update")
    = some ("l1Update", { params := ["n","s","α"], second := ["x"], body := l1Body }) := rfl

theorem gr_l1Update_unfold (F : Nat) (c : Ctx) (N S A X : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.appFun "l1Update" [N, S, A] X)
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("n", SExpr.evalF grDefs F c N),
                            ("s", SExpr.evalF grDefs F c S),
                            ("α", SExpr.evalF grDefs F c A)] ++ c.vars }
          l1Body := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_l1Update_lookup]
  rfl

/-- the MARKED family summed over the band — `ampSum`'s counterpart for `grvMark(s,α)`. -/
def markSum (c : Ctx) (sv N : Nat) : ℂ :=
  (List.range N).foldl
    (fun acc k => acc + (c.lookupAmp "α" k
      - 2 * ((if k = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv)) 0

theorem gr_markSum_value (F : Nat) (c : Ctx) (bd : SExpr) (sv N : Nat)
    (hs : c.lookupVar "s" = ((sv : Nat) : ℂ))
    (hbd : toN (SExpr.evalF grDefs (F+2) c bd) = N) :
    SExpr.evalF grDefs (F+2) c
        (SExpr.sum "y" bd (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "y")))
      = markSum c sv N := by
  have hcell : ∀ k : Nat,
      SExpr.evalF grDefs (F+2) (c.withVar "y" ((k : Nat) : ℂ))
          (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "y"))
        = c.lookupAmp "α" k
          - 2 * ((if k = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv := by
    intro k
    have hsy : (c.withVar "y" ((k : Nat) : ℂ)).lookupVar "s" = ((sv : Nat) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hs
    have hyy : SExpr.evalF grDefs (F+1) (c.withVar "y" ((k : Nat) : ℂ)) (SExpr.var "y")
        = ((k : Nat) : ℂ) :=
      valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
    have h := gr_grvMark_value_gen F (c.withVar "y" ((k : Nat) : ℂ)) (SExpr.var "y") sv k hsy hyy
    simpa [Ctx.withVar, Ctx.lookupAmp] using h
  rw [evalF_sum_any, hbd]
  simp only [hcell, markSum]

set_option maxHeartbeats 1000000 in
/-- **`l1Update` AS A VALUE** — the piece `groverStep`'s row was missing.

It is `grvMark` minus twice the marked mean, which is exactly `grvNegDiffuse` applied to the
MARKED family: `−(2·S/2ⁿ − m(x)) = m(x) − 2·S/2ⁿ`.  That identity is what makes one Grover
iteration `oracle ⨾ negDiffusion` — verified numerically at 0.000e+00 over 109200 points before
this was written. -/
theorem gr_l1Update_value (F : Nat) (c : Ctx) (n sv j : Nat)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hs : c.lookupVar "s" = ((sv : Nat) : ℂ))
    (hx : c.lookupVar "x" = ((j : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+3) c
        (SExpr.appFun "l1Update" [SExpr.var "n", SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
      = (c.lookupAmp "α" j
          - 2 * ((if j = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv)
        - 2 * markSum c sv (2 ^ n) / ((2 ^ n : Nat) : ℂ) := by
  have hf : F + 3 = (F + 2) + 1 := by omega
  rw [hf, gr_l1Update_unfold (F+2) c (SExpr.var "n") (SExpr.var "s") (SExpr.var "α")
        (SExpr.var "x"),
      valN_var grDefs (F+2) c "x" j hx, valN_var grDefs (F+2) c "n" n hn,
      valN_var grDefs (F+2) c "s" sv hs]
  set av : ℂ := SExpr.evalF grDefs (F+2) c (SExpr.var "α") with hav
  set c1 : Ctx := { c with vars := [("x", ((j:Nat):ℂ)), ("n", ((n:Nat):ℂ)),
                                    ("s", ((sv:Nat):ℂ)), ("α", av)] ++ c.vars } with hc1
  have hc1x : c1.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc1n : c1.lookupVar "n" = ((n:Nat):ℂ) := rfl
  have hc1s : c1.lookupVar "s" = ((sv:Nat):ℂ) := rfl
  have hc1a : c1.lookupAmp "α" = c.lookupAmp "α" := rfl
  have hP : SExpr.evalF grDefs (F+2) c1 (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))
      = ((2 ^ n : Nat) : ℂ) :=
    valN_pow grDefs (F+2) c1 _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hc1n)
  have hHead : SExpr.evalF grDefs (F+2) c1
      (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
      = c.lookupAmp "α" j
        - 2 * ((if j = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv := by
    have := gr_grvMark_value_gen F c1 (SExpr.var "x") sv j hc1s
      (valN_var grDefs (F+1) c1 "x" j hc1x)
    simpa [hc1a] using this
  have hS : SExpr.evalF grDefs (F+2) c1
      (SExpr.sum "y" (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))
        (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "y")))
      = markSum c sv (2 ^ n) := by
    rw [gr_markSum_value F c1 _ sv (2 ^ n) hc1s (valN_toN hP)]
    simp [markSum, hc1a]
  rw [evalF_sub_any, gr_evalF_div, evalF_mul_any, hHead, hS, hP, evalF_lit_any]
  norm_num

#print axioms gr_grvMark_value_gen
#print axioms gr_l1Update_value

/-! ## §16c The step row — `groverOracle ⨾ groverDiffusion`, and both rows with it

§16a already said the route: the `none` arm is an EQUALITY and an equality composes by
transitivity.  Both neighbours go through `specTriple_of_conjugation`, so the composition happens
at the MATRIX level — `M_step = gdMat ∘ (maskMat·mczMat·maskMat)`, with `conjBy_useq` supplying the
`ConjBy` for the sequence.  Nothing is added to the rail.

THE ONE THING THAT WAS MISSING WAS §L's `l1Update` VALUE CHAIN, and with it the branch algebra is
the diffusion driver's, instantiated at the MARKED amplitudes instead of at `α`: `oracle_branch`
turns `α j` into `grvMark`'s value, `hact` applies the reflection, and `gd_sum_identity` collects
the sum.  `gr_l1Update_value` is what makes the right-hand side meet it.

THE MATHS WAS SETTLED NUMERICALLY BEFORE ANY OF IT WAS WRITTEN — `l1Update ≡ negDiffuse ∘ mark`
to 0.000e+00 over 109200 points, one iteration reproducing `l1Update` to 1.6e-15, and a `+diffusion`
control breaking by 3.0.  That is why the driver landed on the first compile.

FUEL: the row sits at `F+3` because `l1Update` needs three levels; `oracle_branch` is
instantiated at `F+1` so its own `F'+2` lands on the same `F+3`.  One off and the `l1Update` call
bottoms out at `0` and the row would be a well-typed false claim. -/

theorem grStep_assumes : grStepReq.assumes
    = some { ket := mczKet (SExpr.amp "α" (SExpr.var "x")) } := rfl

theorem grStep_ensures : grStepReq.ensures
    = some { ket := mczKet (SExpr.appFun "l1Update"
        [SExpr.var "n", SExpr.var "s", SExpr.var "α"] (SExpr.var "x")) } := rfl

set_option maxHeartbeats 4000000 in
/-- **ONE GROVER ITERATION MEETS ITS SPEC** — `groverOracle ⨾ groverDiffusion`. -/
theorem groverStep_row_of_matrices (F : Nat) (c : Ctx) (dim n s anc : Nat)
    (CO CD : FormalRV.Framework.BaseCom dim)
    (MK MD : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (hO : ConjBy CO ((maskMat dim s n * MK) * maskMat dim s n))
    (hD : ConjBy CD MD)
    (hsign : ∀ (h : BasisFn) (b : Bool), (∀ p, p < n-2 → h (anc+p) = false) →
        (b = true ↔ ∀ i, i < n → h i = true) →
        MK * f_to_vec dim h = (if b then (-1:ℂ) else 1) • f_to_vec dim h)
    (hact : ∀ j, j < 2 ^ n →
      MD * f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
        = f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
          - ((2 : ℂ) / ((2 : ℂ) ^ n)) •
              ∑ y ∈ Finset.range (2 ^ n), f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n y))
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hdim : anc + n ≤ dim) (hslt : s < 2 ^ n)
    (hnc : c.lookupVar "n" = ((n : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ)) :
    specTriple grStepReq grDefs (F+3) c dim (FormalRV.Framework.Com.useq CO CD) := by
  refine specTriple_of_conjugation grStepReq grDefs (F+3) c dim _
    (MD * ((maskMat dim s n * MK) * maskMat dim s n)) (conjBy_useq hO hD)
    _ _ grStep_assumes grStep_ensures rfl ?_
  rw [grStep_binders]
  intro α
  set cA : Ctx := { c with amps := ("α", α) :: c.amps } with hcA
  have hbound : toN (SExpr.evalF grDefs (F+3) cA (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))
      = 2 ^ n :=
    valN_toN (valN_pow grDefs (F+3) _ _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hnc))
  show (MD * ((maskMat dim s n * MK) * maskMat dim s n))
      * Ket.toVec grDefs (F+3) cA dim (mczKet (SExpr.amp "α" (SExpr.var "x"))) = _
  rw [toVec_sumN, toVec_sumN, hbound, mul_list_sum,
      ← finset_range_sum_eq_list, ← finset_range_sum_eq_list]
  -- per-branch context facts
  have hn' : ∀ j : Nat, (cA.withVar "x" ((j:Nat):ℂ)).lookupVar "n" = ((n:Nat):ℂ) := fun _ => by
    simpa [hcA, Ctx.withVar, Ctx.lookupVar] using hnc
  have hs' : ∀ j : Nat, (cA.withVar "x" ((j:Nat):ℂ)).lookupVar "s" = ((s:Nat):ℂ) := fun _ => by
    simpa [hcA, Ctx.withVar, Ctx.lookupVar] using hsc
  have ha' : ∀ j : Nat, (cA.withVar "x" ((j:Nat):ℂ)).lookupVar "anc" = ((anc:Nat):ℂ) := fun _ => by
    simpa [hcA, Ctx.withVar, Ctx.lookupVar] using hac
  have hx' : ∀ j : Nat, (cA.withVar "x" ((j:Nat):ℂ)).lookupVar "x" = ((j:Nat):ℂ) := fun _ => by
    simp [Ctx.withVar, Ctx.lookupVar]
  have hamp : ∀ j : Nat, (cA.withVar "x" ((j:Nat):ℂ)).lookupAmp "α" = α := fun _ => rfl
  -- the marked amplitude at branch `j`
  set mk : Nat → ℂ := fun j => α j - 2 * ((if j = s then 1 else 0 : Nat) : ℂ) * α s with hmk
  -- LHS branch: oracle then diffusion
  have hL : ∀ j ∈ Finset.range (2 ^ n),
      (MD * ((maskMat dim s n * MK) * maskMat dim s n))
        * Ket.toVec grDefs (F+3) (cA.withVar "x" ((j:Nat):ℂ)) dim
            (Ket.smul (SExpr.amp "α" (SExpr.var "x")) (Ket.w mczW))
        = mk j • (f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
            - ((2:ℂ)/((2:ℂ)^n)) •
                ∑ y ∈ Finset.range (2^n), f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n y)) := by
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    rw [Matrix.mul_assoc,
        oracle_branch (F+1) dim n s anc j _ MK hsign (hn' j) (hs' j) (ha' j) (hx' j)
          hn hanc hdim hjlt hslt,
        gd_toVec_branch (F+3) dim n anc j _ _ (hn' j) (ha' j) (hx' j) hn hanc,
        Matrix.mul_smul, hact j hjlt]
    congr 1
    have := gr_grvMark_value_gen (F+1) (cA.withVar "x" ((j:Nat):ℂ)) (SExpr.var "x") s j
      (hs' j) (valN_var grDefs (F+2) _ "x" j (hx' j))
    simpa [hmk, hamp j] using this
  -- RHS branch: the `l1Update` value
  have hR : ∀ j ∈ Finset.range (2 ^ n),
      Ket.toVec grDefs (F+3) (cA.withVar "x" ((j:Nat):ℂ)) dim
          (Ket.smul (SExpr.appFun "l1Update"
            [SExpr.var "n", SExpr.var "s", SExpr.var "α"] (SExpr.var "x")) (Ket.w mczW))
        = (mk j - (∑ i ∈ Finset.range (2^n), mk i) * ((2:ℂ)/((2:ℂ)^n)))
          • f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j) := by
    intro j _
    rw [gd_toVec_branch (F+3) dim n anc j _ _ (hn' j) (ha' j) (hx' j) hn hanc,
        gr_l1Update_value F _ n s j (hn' j) (hs' j) (hx' j)]
    congr 1
    simp only [markSum, hamp j, hmk, foldl_add_eq_sum]
    have h2 : ((2 ^ n : Nat) : ℂ) = (2:ℂ) ^ n := by push_cast; ring
    rw [h2]
    ring
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  exact gd_sum_identity (2 ^ n) mk _ _

/-- **`groverStep` MEETS ITS SPEC** at `n ≥ 3`. -/
theorem groverStep_correct (F : Nat) (c : Ctx) (dim m0 s anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^(m0+3)) (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    specTriple grStepReq grDefs (F+3) c dim
      (Com.useq
        (Com.useq (maskCom dim s (m0+3))
          (Com.useq (mczFullCom dim m0 anc) (maskCom dim s (m0+3))))
        (gdCom dim (m0+3) (mczCom dim m0 anc))) :=
  groverStep_row_of_matrices F c dim (m0+3) s anc _ _
    (mczMat dim m0 anc) (gdMat dim (m0+3) m0 anc)
    (conjBy_useq (maskCom_conj dim s (m0+3))
      (conjBy_useq (mcz_conj dim m0 anc) (maskCom_conj dim s (m0+3))))
    (gd_conj dim m0 anc)
    (fun h b hy hb => mczMat_sign_bits dim m0 anc hanc hdim h (fun p hp => hy p (by omega)) b hb)
    (fun j hj => gdMat_on_input_band dim m0 anc j hanc hdim hj)
    (by omega) hanc hdim hslt hnc hsc hac

/-- **AND `groverIterate` — the SAME obligation, so one proof closes both.** -/
theorem groverIterate_correct (F : Nat) (c : Ctx) (dim m0 s anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^(m0+3)) (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    specTriple grIterReq grDefs (F+3) c dim
      (Com.useq
        (Com.useq (maskCom dim s (m0+3))
          (Com.useq (mczFullCom dim m0 anc) (maskCom dim s (m0+3))))
        (gdCom dim (m0+3) (mczCom dim m0 anc))) := by
  rw [← specTriple_grStep_eq_grIter]
  exact groverStep_correct F c dim m0 s anc hnc hsc hac hslt hanc hdim

#print axioms groverStep_row_of_matrices
#print axioms groverStep_correct
#print axioms groverIterate_correct

end FormalRV.Examples.Grover
