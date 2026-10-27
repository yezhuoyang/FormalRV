/-
  **THE LIST-LEVEL RECORD-BAND DRIVER** — the `2^d - 1`-fold analogue of the one-wire
  `satisfiesKetStab_of_two_branches`, and the artifact the three `Lookup.prog` rows need.

  **NOTHING HERE CLOSES A ROW**, and no name ends in `_correct` — `survey_basis_rows.py` keys
  rows on that stem and never inspects hypotheses.  The `d = 2` reduction that used to live in
  §5 was DELETED on 2026-08-25: it was VACUOUS (unbounded binders). Its corrected, bounded
  replacement is in `Corpus/Lookup/SegCohD2.lean`.

  ✅ The `| none =>` arm was CORRECTED in `QParamMeaning.lean` (2026-08-25), so these rows are
  stated against the REAL `specTriple`, not a local copy of a proposed obligation. Before that flip
  all three Lookup rows were FALSE AS WRITTEN: the record band ends MAXIMALLY MIXED
  (`diag = [0.125]*8` measured at `d = 2`) while full-`dim` equality demanded `|0>` there.

  ## WHAT IS PROVED (all `#print axioms`-clean; no sorry, no axiom, no native_decide)
  * The driver itself is general and lives in `QParamSpec/Basis/RecordMixture.lean`: blindness of
        `forgetRest` at an ARBITRARY member of the rest-band (`forgetRest_mem_blind`), the branch
        sums over a record band, and `satisfiesKetStab_of_branches` / `_of_full_band` /
        `_of_two_branches` (the one-wire case, which the list driver SUBSUMES).
  * §3  BOTH controls: `branch_mixture_accepted_and_full_equality_refuses` (it accepts what the old
        arm refused) and `list_driver_still_refutes_a_named_wire_error` (it still refuses a real
        error). A driver that only ever accepts would be worthless.
  * §5  the `unaryQROMSegCoh` lane at `d = 2`. its two REDUCTION theorems were DELETED as VACUOUS
        — see the §5 note and `Corpus/Lookup/SegCohD2.lean`. BOTH SIDES MEASURED OFF THE PARSE:
        the wires the `ensures` does not name, and the record slots the ELABORATED CIRCUIT writes,
        are BOTH `[7, 8, 9]`. Plus `lkSeg_branch_core_always_exists`, which shows the reduction's
        second conjunct hides no unsatisfiable side condition.
  * §6  a finding on a SHIPPED lane: Grover's `comReady` pin is three fuel short of `isGround`.
-/
import FormalRV.Examples.Lookup.Proof
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.Basis.RecordMixture
import FormalRV.Examples.Grover.GadgetSpec
open FormalRV.QParamSpec
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.dupNamespace false
set_option maxHeartbeats 1600000
set_option maxRecDepth 800000

namespace FormalRV.Examples.Lookup.ListDriver

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.Basis
open Matrix

/-! ## §0 THE CORRECTED ARM, COPIED (agentARM) — `forgetRest` and `satisfiesKetStab` -/

-- `c_eval_resetAt`, `resetAt_blind_to_X`, `resetAt_of_support` and `forgetRest_of_support` live in
-- `QParamSpec/QParamMeaning.lean` §1c′; `proj0_σx_eq` and `proj_eq_pad` in `Core/UComUnitary.lean`;
-- `pad_sandwich` in `Core/DensitySem.lean`; `pure_diag_one` and `pure_flip_ne` in
-- `Core/GateDecompositions.lean`; the `|f⟩⟨f| ≠ 0` fact is `CircPairRail.outerOf_self_ne_zero`.

theorem σx_proj1_σx : σx * BaseUCom.bool_to_matrix true * σx
    = BaseUCom.bool_to_matrix false := by
  show σx * proj1 * σx = proj0
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

theorem σx_proj0_eq : σx * BaseUCom.bool_to_matrix false = BaseUCom.bool_to_matrix true * σx := by
  show σx * proj0 = proj1 * σx
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

-- proj_conjTranspose: the ONE copy is BaseUCom.proj_conjTranspose (Core/UComUnitary.lean §2b).  ITS ARGUMENT ORDER IS (q dim b), matching BaseUCom.proj; the copy here took (dim w b).

/-! ## §3 THE CONTROLS — the driver must ACCEPT what full equality refuses,
    and it must still REFUSE an error on a NAMED wire.

Both are at `dim = 3` with a rest-set of **TWO** wires, so neither is the degenerate one-wire
case `satisfiesKetStab_of_two_branches` already covered. -/

/-- an `X` on a wire moves a computational-basis pure state to its neighbour. -/
theorem xConj_pure (dim w : Nat) (hw : w < dim) (f : BasisFn) :
    xConj dim w (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (update f w (!f w)) * (f_to_vec dim (update f w (!f w)))ᴴ := by
  show pad_u dim w σx * (f_to_vec dim f * (f_to_vec dim f)ᴴ) * pad_u dim w σx = _
  rw [← pad_u_σx_on_f_to_vec dim w hw f, Matrix.conjTranspose_mul, pad_u_conjTranspose,
    σx_conjTranspose]
  simp only [Matrix.mul_assoc]

/-! ### §3a THE PARSED KET both controls use: `{{ |0⟩_q[0] }}` at `dim = 3` — it NAMES wire `0`,
    so its rest-set is the TWO-wire band `[1,2]`. -/

theorem wit_restWires (de : DefEnv) (fuel : Nat) (c : Ctx) :
    restWires 3 (Ket.wires de fuel c (.w (.ketConst false (.one .q (.lit 0))))) = [1, 2] := by
  have hb : Band.wires de fuel c (Band.one Space.q (SExpr.lit 0)) = [0] := by
    simp [Band.wires, SExpr.evalF, toN, toI]
  show restWires 3 (Band.wires de fuel c (Band.one Space.q (SExpr.lit 0))) = [1, 2]
  rw [hb]; rfl

/-- **AND THAT REST-SET IS NOT A SINGLETON** — so `satisfiesKetStab_of_two_branches` is
    literally inapplicable at this point.  The witnesses below are in the regime the list driver
    was built for. -/
theorem wit_restWires_is_not_a_singleton : ∀ w : Nat, ([1, 2] : List Nat) ≠ [w] := by
  intro w h
  simpa using congrArg List.length h

abbrev f0 : BasisFn := fun _ => false
abbrev g2 : BasisFn := update f0 2 true
abbrev g1 : BasisFn := update f0 1 true
abbrev g12 : BasisFn := update g2 1 true

/-- the target of the witness ket: `|000⟩⟨000|`. -/
noncomputable abbrev T3 : DensityMat 3 := f_to_vec 3 f0 * (f_to_vec 3 f0)ᴴ

/-- the FOUR branches of a two-wire record band, computed. -/
theorem wit_branches (A : DensityMat 3) :
    branchSum 3 (allMasks [1, 2]) A
      = A + xConj 3 2 A + (xConj 3 1 A + xConj 3 1 (xConj 3 2 A)) := by
  show branchSum 3 ([[], [2]] ++ [[1], [1, 2]]) A = _
  rw [branchSum_append]
  simp only [branchSum_cons, branchSum_nil, flipBy_cons, flipBy_nil, add_zero]

/-- the projector onto `|0⟩` on BOTH record wires — the separating measurement of the control. -/
noncomputable abbrev Q3 : Square 3 := BaseUCom.proj 1 3 false * BaseUCom.proj 2 3 false

theorem Q3_kills (f : BasisFn) (h : f 1 = true ∨ f 2 = true) :
    Q3 * (f_to_vec 3 f * (f_to_vec 3 f)ᴴ) = 0 := by
  have hv : Q3 * f_to_vec 3 f = 0 := by
    show BaseUCom.proj 1 3 false * BaseUCom.proj 2 3 false * f_to_vec 3 f = 0
    rw [Matrix.mul_assoc, proj_false_on_f_to_vec 3 2 (by omega)]
    by_cases h2 : f 2 = true
    · rw [if_pos h2, Matrix.mul_zero]
    · rw [if_neg h2, proj_false_on_f_to_vec 3 1 (by omega)]
      rcases h with h1 | h2'
      · rw [if_pos h1]
      · exact absurd h2' h2
  rw [← Matrix.mul_assoc, hv, Matrix.zero_mul]

theorem Q3_keeps (f : BasisFn) (h1 : f 1 = false) (h2 : f 2 = false) :
    Q3 * (f_to_vec 3 f * (f_to_vec 3 f)ᴴ) = f_to_vec 3 f * (f_to_vec 3 f)ᴴ := by
  have hv : Q3 * f_to_vec 3 f = f_to_vec 3 f := by
    show BaseUCom.proj 1 3 false * BaseUCom.proj 2 3 false * f_to_vec 3 f = _
    rw [Matrix.mul_assoc, proj_false_on_f_to_vec 3 2 (by omega), h2, if_neg (by simp),
      proj_false_on_f_to_vec 3 1 (by omega), h1, if_neg (by simp)]
  rw [← Matrix.mul_assoc, hv]

/-- **CONTROL 1 — THE DRIVER ACCEPTS A MAXIMALLY MIXED RECORD BAND, WHICH THE `none` ARM'S
FULL `dim`-WIDE EQUALITY REFUSES.**

This is the measured defect in miniature and at the RIGHT arity: the numerical run of
`unaryQROMSegCoh` at `d = 2` came back with `diag = [0.125]*8` on THREE record wires while the
`ensures` target is pure there.  Here `|rs| = 2`, the run is the full four-branch mixture
`¼(|000⟩ + |001⟩ + |010⟩ + |011⟩)` (diagonal `[0.25]*4` on the band), the driver discharges the
obligation, and `ρ ≠ target`. -/
theorem branch_mixture_accepted_and_full_equality_refuses :
    ∃ ρ : DensityMat 3,
      (∀ (de : DefEnv) (fuel : Nat) (c : Ctx),
        satisfiesKetStab de fuel c 3 (.w (.ketConst false (.one .q (.lit 0)))) ρ)
      ∧ (∀ (de : DefEnv) (fuel : Nat) (c : Ctx),
          ρ ≠ Ket.toVec de fuel c 3 (.w (.ketConst false (.one .q (.lit 0))))
              * (Ket.toVec de fuel c 3 (.w (.ketConst false (.one .q (.lit 0)))))ᴴ) := by
  refine ⟨branchSum 3 (allMasks [1, 2]) ((4 : ℂ)⁻¹ • T3), ?_, ?_⟩
  · intro de fuel c
    refine satisfiesKetStab_of_branches de fuel c 3 _ (allMasks [1, 2]) ((4 : ℂ)⁻¹ • T3) _
      ?_ rfl ?_
    · rw [wit_restWires de fuel c]; exact allMasks_sub [1, 2]
    · rw [toVec_ketConst_false, allMasks_length]
      show (2 ^ 2 : Nat) • ((4 : ℂ)⁻¹ • T3) = T3
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      norm_num
  · intro de fuel c hEq
    rw [toVec_ketConst_false] at hEq
    -- both sides multiplied by `Q3`
    have hL : Q3 * branchSum 3 (allMasks [1, 2]) ((4 : ℂ)⁻¹ • T3) = (4 : ℂ)⁻¹ • T3 := by
      rw [wit_branches]
      have e2 : xConj 3 2 ((4 : ℂ)⁻¹ • T3) = (4 : ℂ)⁻¹ • (f_to_vec 3 g2 * (f_to_vec 3 g2)ᴴ) := by
        rw [xConj_smul, xConj_pure 3 2 (by omega)]; rfl
      have e1 : xConj 3 1 ((4 : ℂ)⁻¹ • T3) = (4 : ℂ)⁻¹ • (f_to_vec 3 g1 * (f_to_vec 3 g1)ᴴ) := by
        rw [xConj_smul, xConj_pure 3 1 (by omega)]; rfl
      have e12 : xConj 3 1 (xConj 3 2 ((4 : ℂ)⁻¹ • T3))
          = (4 : ℂ)⁻¹ • (f_to_vec 3 g12 * (f_to_vec 3 g12)ᴴ) := by
        rw [e2, xConj_smul, xConj_pure 3 1 (by omega)]
        norm_num
      rw [e12, e2, e1, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add]
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
      rw [Q3_keeps f0 rfl rfl, Q3_kills g2 (Or.inr (by simp [g2, update])),
        Q3_kills g1 (Or.inl (by simp [g1, update])),
        Q3_kills g12 (Or.inr (by simp [g12, g2, update]))]
      simp
    rw [hEq, Q3_keeps f0 rfl rfl] at hL
    -- read one diagonal entry: `1 = ¼`
    have hlt : funbool_to_nat 3 f0 < 2 ^ 3 := funbool_to_nat_lt 3 f0
    have hd : (f_to_vec 3 f0 * (f_to_vec 3 f0)ᴴ)
          ⟨funbool_to_nat 3 f0, hlt⟩ ⟨funbool_to_nat 3 f0, hlt⟩
        = (4 : ℂ)⁻¹ * ((f_to_vec 3 f0 * (f_to_vec 3 f0)ᴴ)
          ⟨funbool_to_nat 3 f0, hlt⟩ ⟨funbool_to_nat 3 f0, hlt⟩) :=
      congrFun (congrFun hL _) _
    rw [pure_diag_one 3 f0 hlt] at hd
    norm_num at hd

/-- **CONTROL 2 — AND IT STILL REFUSES AN ERROR ON A WIRE THE `ensures` NAMES.**  Same
`dim`, same TWO-wire rest-set: a state differing from the target on wire `0` — which the ket names —
is rejected.  Without this the list driver would be the
`unsatisfiable-hypothesis-passes-every-gate` pattern in reverse: blind to everything. -/
theorem list_driver_still_refutes_a_named_wire_error :
    ∃ ρ : DensityMat 3,
      ∀ (de : DefEnv) (fuel : Nat) (c : Ctx),
        ¬ satisfiesKetStab de fuel c 3 (.w (.ketConst false (.one .q (.lit 0)))) ρ := by
  refine ⟨f_to_vec 3 (update f0 0 true) * (f_to_vec 3 (update f0 0 true))ᴴ, ?_⟩
  intro de fuel c
  show ¬ (forgetRest 3 (restWires 3 (Ket.wires de fuel c _)) _
        = forgetRest 3 (restWires 3 (Ket.wires de fuel c _)) _)
  rw [wit_restWires de fuel c, toVec_ketConst_false]
  have hbad : forgetRest 3 [1, 2]
      (f_to_vec 3 (update f0 0 true) * (f_to_vec 3 (update f0 0 true))ᴴ)
      = f_to_vec 3 (update f0 0 true) * (f_to_vec 3 (update f0 0 true))ᴴ := by
    refine forgetRest_of_support 3 [1, 2] _ (outer_conjTranspose _) (fun v hv => ?_)
    have hv3 : v < 3 := by
      rcases List.mem_cons.mp hv with rfl | hv' <;> [omega; skip]
      rw [List.mem_singleton.mp hv']; omega
    have hz : update f0 0 true v = false := by
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp [update]
      · rw [List.mem_singleton.mp hv']; simp [update]
    rw [← Matrix.mul_assoc, proj_false_on_f_to_vec 3 v hv3, hz, if_neg (by simp)]
  have hgood : forgetRest 3 [1, 2] T3 = T3 := by
    refine forgetRest_of_support 3 [1, 2] _ (outer_conjTranspose _) (fun v hv => ?_)
    have hv3 : v < 3 := by
      rcases List.mem_cons.mp hv with rfl | hv' <;> [omega; skip]
      rw [List.mem_singleton.mp hv']; omega
    rw [← Matrix.mul_assoc, proj_false_on_f_to_vec 3 v hv3, if_neg (by simp)]
  rw [hbad, hgood]
  exact pure_flip_ne 3 0 (by omega)

/-! ## §4 ✅ NO LOCAL COLUMN — `specTriple`'s OWN `| none =>` ARM IS THE CORRECTED ONE

This section used to carry a `specTripleMarginal` copy of the obligation plus a bridge from the old
`specTriple`.  Both are gone: `QParamMeaning.specTriple`'s `| none =>` line IS `satisfiesKetStab`
now, so §5's rows are stated against the REAL obligation and need no bridge.  (The bridge could not
have survived anyway — it took the OLD `specTriple` as a hypothesis, and after the flip there is no
old `specTriple` to bridge FROM.) -/

#print axioms branch_mixture_accepted_and_full_equality_refuses
#print axioms list_driver_still_refutes_a_named_wire_error

end FormalRV.Examples.Lookup.ListDriver

/-! ## §5 THE LANE — `unaryQROMSegCoh` AT `d = 2`, WHERE THE RECORD BAND IS THREE WIRES

**BOTH SIDES ARE MEASURED OFF THE PARSE AT THE SAME POINT, AND THEY AGREE.**  §5b computes the
wires the `ensures` does NOT name; §5c computes the record slots the ELABORATED CIRCUIT writes.
Both are `[7, 8, 9]` — so the driver's `rs` is exactly the block's own record band, and `allMasks`
of it has `2^3 = 8` branches, matching the measured `diag = [0.125]*8`. -/

namespace FormalRV.Examples.Lookup.ListDriverLane

open FormalRV.Examples.Lookup
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Examples.Lookup.ListDriver
open Matrix

/-! ### §5a THE `ensures` KET, WRITTEN OUT — and the `rfl` that ties it to the FILE -/

noncomputable def lkSegKet : Ket :=
  Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
    (Ket.smul (SExpr.amp "α" (.var "k"))
      (Ket.w
        (Writer.tensor
          (Writer.tensor
            (Writer.tensor
              (Writer.ketE (.var "k")
                (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d"))))
              (Writer.ketE
                (SExpr.app "xorLow"
                  [.var "W", .var "y",
                   SExpr.mul (.var "u")
                     (SExpr.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "k")))])
                (Band.strided .q (.var "posBase")
                  (.add (.var "posBase") (.mul (.var "posStride") (.var "W")))
                  (.var "posStride"))))
            (Writer.ketConst false
              (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d")))))
          (Writer.ketE (.var "u") (Band.one .q (.var "ctlW"))))))

theorem lkSegKet_is_the_parse : lkSegReq.ensures = some { ket := lkSegKet } := rfl

/-- the `assumes`, likewise off the parse. -/
noncomputable def lkSegPre : Assertion := lkSegReq.assumes.getD { ket := lkSegKet }

theorem lkSegPre_is_the_parse : lkSegReq.assumes = some lkSegPre := rfl

/-! ### §5b THE `d = 2` SEPARATED POINT — every conjunct of the block's `requires` holds at it
    (`addr [0,1]`, `anc [2,3]`, `pos [4,5]`, `ctl 6`, records `[7,8,9]`, `dim 10`). -/

noncomputable def ctx2 : Ctx :=
  { vars := [("d", ((2:Nat):ℂ)), ("W", ((2:Nat):ℂ)), ("addrBase", ((0:Nat):ℂ)),
             ("ancBase", ((2:Nat):ℂ)), ("posBase", ((4:Nat):ℂ)), ("posStride", ((1:Nat):ℂ)),
             ("segLen", ((2:Nat):ℂ)), ("segStride", ((0:Nat):ℂ)), ("ctlW", ((6:Nat):ℂ)),
             ("cb", ((7:Nat):ℂ)), ("base", ((0:Nat):ℂ)), ("tOff", ((0:Nat):ℂ)),
             ("dim", ((10:Nat):ℂ))],
    arrs := [("T", fun _ => ((1:Nat):ℂ))] }

/-- the context `underBinders` hands the body — `∀ y < 2^W . ∀ u < 2 . ∀α .`, in that order. -/
noncomputable def ctxAt (jy ju : Nat) (g : ℕ → ℂ) : Ctx :=
  { ((ctx2.withVar "y" ((jy : Nat) : ℂ)).withVar "u" ((ju : Nat) : ℂ)) with
      amps := ("α", g) :: ((ctx2.withVar "y" ((jy : Nat) : ℂ)).withVar "u"
        ((ju : Nat) : ℂ)).amps }

/-- **THE WIRES THE `ensures` NAMES, AT EVERY BINDER INSTANCE.**  `Ket.wires` reads the
    BANDS, and no band of this block mentions `y`, `u` or `α` — so the rest-set is the same at every
    point of the `∀` prefix, which is what makes ONE `rs` serve the whole row. -/
theorem lkSeg_wires_at_d2 (jy ju : Nat) (g : ℕ → ℂ) :
    Ket.wires lkDefs 64 (ctxAt jy ju g) lkSegKet
      = [0,1,4,5,2,3,6, 0,1,4,5,2,3,6, 0,1,4,5,2,3,6, 0,1,4,5,2,3,6] := by
  simp [lkSegKet, ctxAt, ctx2, Ctx.withVar, Ket.wires, Writer.wires, Band.wires, SExpr.evalF,
    Ctx.lookupVar, toN, toI]
  norm_num
  decide

/-- **AND THE REST-SET IS THE THREE-WIRE RECORD BAND `[cb, cb+1, cb+2] = [7,8,9]`.** -/
theorem lkSeg_restWires_at_d2 (jy ju : Nat) (g : ℕ → ℂ) :
    restWires 10 (Ket.wires lkDefs 64 (ctxAt jy ju g) lkSegKet) = [7, 8, 9] := by
  rw [lkSeg_wires_at_d2]; decide

/-! ### §5c THE CIRCUIT SIDE, AT THE SAME POINT — the SELF-RECURSIVE gadget ELABORATES,
    and the record slots it writes are the SAME three wires.

**THE `.call` IS NOT THE BLOCKER.**  `Circ.toBaseCom` refuses an un-inlined `.call`, but at a
CONCRETE `d` `elabAt` resolves BOTH recursive calls; `isGround` is `true` from fuel 13 (`d = 1`),
19 (`d = 2`), 25 (`d = 3`).

**AND `comReady` IS THE WRONG READINESS TEST — SEE §5c′.** -/

def aenvT : ArrEnv := [("T", fun _ => 1)]

/-- the same numbers on the `VarEnv` side. -/
def env2 : VarEnv :=
  [("d", 2), ("W", 2), ("addrBase", 0), ("ancBase", 2), ("posBase", 4), ("posStride", 1),
   ("segLen", 2), ("segStride", 0), ("ctlW", 6), ("base", 0), ("tOff", 0), ("cb", 7)]

def env1 : VarEnv :=
  [("d", 1), ("W", 2), ("addrBase", 0), ("ancBase", 1), ("posBase", 2), ("posStride", 1),
   ("segLen", 2), ("segStride", 0), ("ctlW", 4), ("base", 0), ("tOff", 0), ("cb", 5)]

def env3 : VarEnv :=
  [("d", 3), ("W", 2), ("addrBase", 0), ("ancBase", 3), ("posBase", 6), ("posStride", 1),
   ("segLen", 2), ("segStride", 0), ("ctlW", 8), ("base", 0), ("tOff", 0), ("cb", 9)]

/-- the record slot of every `measure` **that is already a literal**, in source order. -/
def recLits : Circ → List Nat
  | .measure _ (.lit r)                                          => [r]
  | .seq a b | .ite _ a b                                        => recLits a ++ recLits b
  | .cif _ b | .embed _ b | .ctrl _ b | .cifPar _ _ _ _ b       => recLits b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => recLits b
  | _                                                            => []

/-- …and the `cif` guard of every classical read. -/
def cifLits : Circ → List Nat
  | .cif (.lit r) b                                              => r :: cifLits b
  | .seq a b | .ite _ a b                                        => cifLits a ++ cifLits b
  | .cifPar _ _ (.lit r) _ b                                     => r :: cifLits b
  | .cif _ b | .embed _ b | .ctrl _ b | .cifPar _ _ _ _ b       => cifLits b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => cifLits b
  | _                                                            => []

/-! ### §5c′ A FINDING — **`comReady = true` IS NOT A WITNESS THAT ELABORATION FINISHED.**

`Circ.comReady` (`GateLangLower.lean:49`) is only "no `.call`, no `.prim`".  `Circ.instantiate`'s
`| 0, _, c => c` arm returns a fuel-starved subterm RAW, and a raw `measure`/`H`/`X` passes
`comReady` while its index expressions are still SYMBOLIC.  So `comReady` accepts terms that
`toBaseCom` will happily lower — with every free variable evaluated to `0`
(`gadget-body-free-names-are-silently-wrong-circuits`, now reachable through the FUEL).

MEASURED GAP on this gadget, `comReady` vs `isGround`: `d=1` **7 vs 13**, `d=2` **13 vs 19**,
`d=3` **19 vs 25** — six fuel levels every time.  In that window the `d=1` elaborate is call-free
and contains `measure (ancBase + (d-1)) ↦ (cb + 2^d) - 2` with `ancBase`, `d`, `cb` FREE. -/

/-- **THE GAP, COMPILED.**  At fuel 7 the `d = 1` body is `comReady` — so `toBaseCom` does NOT
    refuse it — and it is NOT ground. -/
theorem lkSeg_comReady_is_not_ground :
    (elabAt lkGadgets aenvT 7 env1 lkSegBody).comReady = true
      ∧ isGround (elabAt lkGadgets aenvT 7 env1 lkSegBody) = false := ⟨rfl, rfl⟩

/-- …and the damage is exactly the record slot: at fuel 7 NO `measure` carries a literal record
    index (the one measurement is still the symbolic `(cb + 2^d) - 2`), while the GROUND term at
    fuel 13 records to wire `5`. -/
theorem lkSeg_symbolic_record_at_comReady_fuel :
    recLits (elabAt lkGadgets aenvT 7 env1 lkSegBody) = []
      ∧ recLits (elabAt lkGadgets aenvT 13 env1 lkSegBody) = [5] := ⟨by decide, by decide⟩

/-- **AND HERE IS THE WIRE IT WOULD LAND ON.**  `Circ.toBaseCom` evaluates that surviving
    `GExpr` in whatever `VarEnv` it is handed; at the empty env — the shape used all over
    `Arithmetic/Corpus/*` — `lkRecSlot` is `(0 + 2^0) - 2 = 0` by `Nat` monus.  The record would be
    written to WIRE 0, which at this layout is `addrBase`. -/
theorem lkSeg_symbolic_record_evaluates_to_zero :
    lkRecSlot.eval [] aenvT = 0 ∧ lkRecSlot.eval env1 aenvT = 5 := ⟨rfl, rfl⟩

/-- ✅ **THE GROUND FUEL, PINNED BOTH WAYS.** -/
theorem lkSeg_ground_fuel :
    isGround (elabAt lkGadgets aenvT 18 env2 lkSegBody) = false
      ∧ isGround (elabAt lkGadgets aenvT 19 env2 lkSegBody) = true := ⟨rfl, rfl⟩

/-- **THE CIRCUIT WRITES EXACTLY `[7,8,9]`, AND READS EXACTLY `[7,8,9]`** — `2^d - 1 = 3`
    record wires at `cb = 7`, the same list `lkSeg_restWires_at_d2` computes from the SPEC.
    At the GROUND fuel 19, not at the `comReady` fuel 13 (where it is `[7,9]`). -/
theorem lkSeg_recLits_at_d2 :
    recLits (elabAt lkGadgets aenvT 19 env2 lkSegBody) = [7, 8, 9] := by decide

theorem lkSeg_cifLits_at_d2 :
    cifLits (elabAt lkGadgets aenvT 19 env2 lkSegBody) = [7, 8, 9] := by decide

/-- …and the `comReady` fuel really does give a DIFFERENT, SHORTER record list — this is the
    defect above, on the row this lane is about. -/
theorem lkSeg_comReady_fuel_loses_a_record_wire :
    recLits (elabAt lkGadgets aenvT 13 env2 lkSegBody) = [7, 9] := by decide

/-- …and at `d = 1` the band is ONE wire (`satisfiesKetStab_of_two_branches`'s regime),
    at `d = 3` it is SEVEN — `2^d - 1` wide, so the two-branch driver covers only the smallest
    instance of this block and the LIST driver is what the rest needs. -/
theorem lkSeg_recLits_grows :
    (recLits (elabAt lkGadgets aenvT 13 env1 lkSegBody)).length = 1
      ∧ (recLits (elabAt lkGadgets aenvT 19 env2 lkSegBody)).length = 3
      ∧ (recLits (elabAt lkGadgets aenvT 25 env3 lkSegBody)).length = 7 :=
  ⟨by decide, by decide, by decide⟩

/-! ### §5d THE ROW, REDUCED TO ONE CIRCUIT FACT

Everything SPEC-side is discharged: the parse, the three-deep `∀` prefix, the `none` dispatch, the
rest-wire set and the marginal obligation.  What is left is a statement purely about the CIRCUIT,
and it is exactly the shape the simulation measured — the run is the EIGHT-branch mixture over the
three record wires of a common core, and eight copies of that core are the target.

THIS IS A REDUCTION, NOT THE ROW.  `h` is a hypothesis and nothing here proves it. -/

noncomputable def inVec (jy ju : Nat) (g : ℕ → ℂ) : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ :=
  Assertion.toVec lkDefs 64 (ctxAt jy ju g) 10 lkSegPre

noncomputable def outVec (jy ju : Nat) (g : ℕ → ℂ) : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ :=
  Ket.toVec lkDefs 64 (ctxAt jy ju g) 10 lkSegKet

/-! **TWO THEOREMS WERE DELETED FROM HERE ON 2026-08-25: THEY WERE VACUOUS.**

`lkSeg_row_at_d2_of_branches` and `lkSeg_row_at_d2_of_run` reduced the `unaryQROMSegCoh` row at
`d = 2` to a hypothesis quantified `∀ (jy ju : Nat)` — **UNBOUNDED**, because their proofs opened
`specTriple`'s prefix with `intro jy _ ju _ g` and THREW THE BOUNDS AWAY. `specTriple`'s prefix is
`∀ y < 2^W . ∀ u < 2 . ∀α`.

That is not a cosmetic slip. The `assumes` writes `|u⟩_q[ctlW]` — ONE wire — so it only ever sees
`Nat.testBit u 0`, while the `ensures` writes `|xorLow(W, y, u*T[…])⟩`, which reads bit 1 of `u`
too. So `inVec jy 0 g = inVec jy 2 g` EXACTLY, while the two targets differ by `1.25e-01`:
the hypothesis pinned one channel output against two different targets and **no `C` satisfied it**.
`SegCohD2.lkSeg_run_hypothesis_is_unsatisfiable` PROVES `∀ C, ¬ h`, axiom-clean.

✅ The replacement is `SegCohD2.lkSeg_row_at_d2_of_run_bounded` — identical conclusion, hypothesis
restricted to `∀ jy < 4, ∀ ju < 2`. It costs exactly two arithmetic facts (`lkSeg_ybound`,
`lkSeg_ubound`), and on that range the equation is TRUE against the REAL lowering: worst residual
`1.8e-16` over 40 points and `3.1e-15` over 240 random-complex-α points, with eleven controls.

THE LESSON, AND IT COST A COMMIT: this file shipped `lkSeg_branch_core_always_exists` as its
anti-vacuity check — but that only witnessed the SECOND CONJUNCT of the hypothesis, not that the
hypothesis as a whole had a MODEL. **An anti-vacuity witness must be about the WHOLE hypothesis.** -/

/-- **THE SECOND CONJUNCT CARRIES NO CONTENT ON ITS OWN** — `A := ¼·2⁻¹ · target` solves it for
    any target whatsoever.  So `h` above is an equation on `C` ALONE, and the reduction has not
    hidden an unsatisfiable side condition (`unsatisfiable-hypothesis-passes-every-gate`). -/
theorem lkSeg_branch_core_always_exists (M : DensityMat 10) :
    (8 : Nat) • ((8 : ℂ)⁻¹ • M) = M := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

#print axioms lkSegKet_is_the_parse
#print axioms lkSegPre_is_the_parse
#print axioms lkSeg_branch_core_always_exists
#print axioms lkSeg_wires_at_d2
#print axioms lkSeg_restWires_at_d2
#print axioms lkSeg_comReady_is_not_ground
#print axioms lkSeg_symbolic_record_at_comReady_fuel
#print axioms lkSeg_symbolic_record_evaluates_to_zero
#print axioms lkSeg_ground_fuel
#print axioms lkSeg_recLits_at_d2
#print axioms lkSeg_cifLits_at_d2
#print axioms lkSeg_comReady_fuel_loses_a_record_wire
#print axioms lkSeg_recLits_grows

end FormalRV.Examples.Lookup.ListDriverLane

/-! ## §6 THE SAME GAP ON A SHIPPED LANE — **MOVED TO THE LANE IT IS ABOUT**

§5c′ found that `comReady = true` is not a witness that elaboration finished.  The same gap is on
`Grover.prog`'s shipped readiness pin (three fuel short), and that finding is about Grover, not
Lookup — so it lives beside `Grover.prog`, as
`FormalRV/QParamSpec/Basis/Grover/FuelPin.lean` (`grover_comReady_is_not_ground`, and
`grover_shipped_fuel_is_ground` discharging it).  Grover itself is SAFE. -/
