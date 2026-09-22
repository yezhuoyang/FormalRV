/-
  FormalRV.Audit.Gidney2025.Resource.Loop3 — §22-§26.

  * §22 `gLoop3Step` — the sixteenth column, and the one VENT-FREE step.
  * §23 `gLoop3` — the seventeenth column, and the first NESTED loop.
  * §25 THE VENT LEDGER — `maskedPhaseFlips`, and the band of cubes it is called in.
  * §26 THE VENT **SPEC** LEDGER — seven value lemmas, every one `Ctx`-GENERAL.

  ⚠ §26's lemmas are `Ctx`-general on purpose: a value lemma pinned to one context cannot be
  reused by the three call sites the vent ledger has.

  Split out of `Gidney2025/ResourceProof.lean` on 2026-08-26; content byte-identical.

  ⚠ THE `private` KEYWORD WAS DROPPED FROM 36 HELPER LEMMAS ACROSS THE LANE, AND FROM NOTHING
  ELSE.  Seventeen of them are spent across what are now module boundaries (`qft_*` by §33,
  `l2_*`/`u2_*`/`l3Total_*` by §31, `evalF_sum_fin` by §30/§31/§32/§33), and a `private` cannot
  cross one.  THE SPLIT IS WHAT MADE THOSE CROSSINGS VISIBLE — inside one 17,101-line file they
  were invisible.  Every statement and every proof is unchanged.
-/
import FormalRV.Audit.Gidney2025.Resource.Qft
open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-! ## §22 ★★★★★★ `gLoop3Step` — THE SIXTEENTH COLUMN, AND THE ONE VENT-FREE STEP

★ **THE PRE-FLIGHT WAS RUN FIRST** (`scripts/ProbeSpecPreflight.lean`, owner's standing
instruction).  `gLoop3Step` needed `--pin j=2,k=0,W3a=3,W3b=1,ell=2,modulus=3` to reach an
admissible point at all; its TWIN `gUnloop3Step` — same eight callees plus the vent — came back
**AGREES on all five keys at `w3 = 2, 3, 4`** (toffoli `31/129/523`, clifford `434/1186/3964`),
which is the strongest available evidence that the shared sub-ledger below is the right one.

★ WHY THIS STEP AND NOT `gLoop4Step`/`gUnloop3Step` FIRST: it is the ONLY one of the three whose
body contains no `powerProduct`/`maskedPhaseFlips` vent, so it closes on the ledger this file
already has.  `toffVent`/`czVent`/`cliffVent` are the one genuinely missing family, and they are
the same family all three of the remaining step columns need.

★ THE FOUR CALLEES ARE A PARTITION AND EVERY ONE OF THEM IS ALREADY PRICED HERE:
`lookupPP(2w₃, ell+1)` (§20), `gidneyModAddSub(ell)` = `gidneyAddNoCarry(ell+1)` (§12c),
`mxDescending(ell+1)` (§6) and `gidneyModAddBackRec(ell, modulus)` — `gidneyModAddBack`'s twin,
identical except that its measurement lands at the caller-supplied OFFSET `rOff`.  Slots do not
reach `Circ.costN?`, so the two cost the same; §22a says so as a theorem rather than by remark.

⚠ THE FUEL FLOOR IS COMPUTED FROM THE PARSE, NOT RAISED UNTIL IT STOPPED MOVING.  The body is a
7-deep `⨾` spine, so statement `i` (0-based) elaborates at `F₀ − 1 − i` (the last two share
`F₀ − 7`).  The deepest demand is the `@ shift` around `gidneyModAddBackRec`: `24` for the callee,
`+1` for the `.embed`, at depth 6 ⇒ `F₀ ≥ 31`, and the call itself one more.  Hence `f + 32`.
-/

qparmspec_def gL3StepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop3Step"

/-! ### §22a THE TWO LEAF PRICES §12 DOES NOT ALREADY CARRY -/

theorem gidneyModAddSub_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyModAddSub" = some d
      ∧ d.params = ["bits", "cb"]
      ∧ d.body = Circ.call "gidneyAddNoCarry"
          [GExpr.add (.var "bits") (.lit 1), .var "cb"] MapExpr.idM :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ a ONE-CALL wrapper: `gidneyModAddSub(bits)` IS `gidneyAddNoCarry(bits+1)`, so it costs
    `gidneyAddNoCarry`'s vector at `n = bits + 1` and needs exactly one more fuel level. -/
theorem gidneyModAddSub_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat)
    (hbE : bitsE.eval eenv aenv = j + 1) :
    (elabAt gGadgets aenv (f + 18) eenv
        (Circ.call "gidneyModAddSub" [bitsE, cbE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j + 1), toff := j + 1, cliff := 14 * j + 13, meas := j + 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyModAddSub_defines
  rw [show f + 18 = f + 17 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 17) eenv hfind [bitsE, cbE] hm,
      hparams, hbody]
  exact gidneyAddNoCarry_elab_cost eenv lenv f _ _ MapExpr.idM rfl j
    (by show bitsE.eval eenv aenv + 1 = j + 2; rw [hbE])

theorem gidneyModAddBackRec_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyModAddBackRec" = some d
      ∧ d.params = ["bits", "p", "rOff", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "bits")) (.lit 1))
                     (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2)))
            (Circ.seq
              (Circ.call "conditionalAddPNC"
                [GExpr.add (.var "bits") (.lit 1),
                 GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2),
                 .var "p", .var "cb"] MapExpr.idM)
              (Circ.seq
                (Circ.H (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1)))
                                   (.lit 2)))
                (Circ.seq
                  (Circ.measure
                    (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2))
                    (GExpr.add (.var "cb") (.var "rOff")))
                  (Circ.cif (GExpr.add (.var "cb") (.var "rOff"))
                    (Circ.X (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1)))
                                       (.lit 2))))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ★★ **THE PERSISTENT-SLOT TWIN COSTS WHAT THE LOCAL-SLOT ONE COSTS.**  `gidneyModAddBackRec`
differs from `gidneyModAddBack` in ONE place — the measurement lands at `c[cb + rOff]` instead of
`c[cb + bits]` — and `Circ.costN?` prices by CONSTRUCTOR, never by slot, so the vector is
`backCost` unchanged.  ⚠ Said as a theorem, not as a remark: the two are different `.prog` units
and a shared price is a claim about the cost walk, not about the text. -/
set_option maxHeartbeats 1000000 in
theorem gidneyModAddBackRec_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE pE rOffE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j pv : Nat)
    (hbE : bitsE.eval eenv aenv = j + 1) (hpE : pE.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 24) eenv
        (Circ.call "gidneyModAddBackRec" [bitsE, pE, rOffE, cbE] m)).costN? 0 lenv aenv
      = some (backCost (j + 1) pv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyModAddBackRec_defines
  rw [show f + 24 = f + 23 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 23) eenv hfind
        [bitsE, pE, rOffE, cbE] hm,
      hparams, hbody, show f + 23 = f + 19 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gConditionalAddPNC_elab_cost eenv lenv (f + 1) _ _ _ _ _ rfl j pv ?_ hpE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
          (show Circ.costN? 0 lenv aenv
              (elabAt gGadgets aenv (f + 19) eenv
                (Circ.cif _ (Circ.X _))) = some ({ cliff := 1 } : Cost) from rfl))))) ?_
  · show (GExpr.add (.lit (bitsE.eval eenv aenv)) (.lit 1)).eval eenv aenv = j + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hbE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, backCost, condAddCost,
      Cost.mk.injEq, show j + 1 + 1 = j + 2 from rfl]
    and_intros <;> first | omega | trivial

/-! ### §22b THE PARSE PIN AND THE CIRCUIT HALF -/

theorem gLoop3Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop3Step" = some d
      ∧ d.params = ["w3", "ell", "modulus", "dlogBase", "resBase", "addrBase", "ppBase",
                    "helpBase", "j", "k", "tOff", "rslot", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "cxCascade"
              [.var "w3", .lit 3,
               GExpr.add (GExpr.add (.var "dlogBase")
                 (GExpr.mul (.lit 3) (GExpr.mul (.var "j") (.var "w3")))) (.lit 1),
               .lit 1, GExpr.add (.var "addrBase") (.var "w3")] MapExpr.idM)
            (Circ.seq
              (Circ.call "cxCascade"
                [.var "w3", .lit 3,
                 GExpr.add (GExpr.add (.var "resBase")
                   (GExpr.mul (.lit 3) (GExpr.mul (.var "k") (.var "w3")))) (.lit 1),
                 .lit 1, .var "addrBase"] MapExpr.idM)
              (Circ.seq
                (Circ.call "lookupPP"
                  [GExpr.mul (.lit 2) (.var "w3"), GExpr.add (.var "ell") (.lit 1),
                   .var "addrBase", .var "ppBase", .var "helpBase", .lit 3, .var "tOff",
                   .var "cb"] MapExpr.idM)
                (Circ.seq
                  (Circ.embed (.var "helpBase")
                    (Circ.call "gidneyModAddSub"
                      [.var "ell",
                       GExpr.sub (GExpr.sub
                         (GExpr.add (.var "cb")
                           (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3"))))
                         (GExpr.mul (.lit 2) (.var "w3"))) (.lit 1)] MapExpr.idM))
                  (Circ.seq
                    (Circ.call "mxDescending"
                      [GExpr.add (.var "ell") (.lit 1), .var "helpBase", .lit 3,
                       GExpr.add (GExpr.sub (GExpr.sub
                         (GExpr.add (.var "cb")
                           (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3"))))
                         (GExpr.mul (.lit 2) (.var "w3"))) (.lit 1)) (.var "ell")] MapExpr.idM)
                    (Circ.seq
                      (Circ.embed (.var "helpBase")
                        (Circ.call "gidneyModAddBackRec"
                          [.var "ell", .var "modulus",
                           GExpr.sub (.var "rslot")
                             (GExpr.add (GExpr.sub
                               (GExpr.add (.var "cb")
                                 (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3"))))
                               (GExpr.mul (.lit 2) (.var "w3")))
                               (GExpr.mul (.lit 2) (.var "ell"))),
                           GExpr.add (GExpr.sub
                             (GExpr.add (.var "cb")
                               (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3"))))
                             (GExpr.mul (.lit 2) (.var "w3")))
                             (GExpr.mul (.lit 2) (.var "ell"))] MapExpr.idM))
                      (Circ.seq
                        (Circ.call "cxCascade"
                          [.var "w3", .lit 3,
                           GExpr.add (GExpr.add (.var "resBase")
                             (GExpr.mul (.lit 3) (GExpr.mul (.var "k") (.var "w3")))) (.lit 1),
                           .lit 1, .var "addrBase"] MapExpr.idM)
                        (Circ.call "cxCascade"
                          [.var "w3", .lit 3,
                           GExpr.add (GExpr.add (.var "dlogBase")
                             (GExpr.mul (.lit 3) (GExpr.mul (.var "j") (.var "w3")))) (.lit 1),
                           .lit 1, GExpr.add (.var "addrBase") (.var "w3")]
                          MapExpr.idM))))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ the step's vector, written at `ell = e + 1` so that every field is ADDITIVE.  `2 ≤ ell` is
    the block's own `requires`; `1 ≤ ell` is all the circuit half needs, and writing `e + 1` is what
    discharges `gidneyAddNoCarry`'s `n = j + 2` and `gidneyModAddBackRec`'s `bits = j + 1` without
    a monus anywhere. -/
def l3StepCost (w3 e tv md : Nat) (tb : Nat → Nat) : Cost :=
  { t     := 7 * ((2 ^ (2 * w3) - 2 * w3 - 1) + 2 * (e + 1))
  , toff  := (2 ^ (2 * w3) - 2 * w3 - 1) + 2 * (e + 1)
  , cliff := 4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff + (14 * e + 13)
             + 2 * (e + 2) + (2 * popCount md (e + 2) + 14 * (e + 1) + 2)
  , meas  := (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 2 }

set_option maxHeartbeats 1000000 in
theorem gLoop3Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w3v e mdv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hwE : wE.eval eenv aenv = w3v) (heE : eE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv) (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 32) eenv
        (Circ.call "gLoop3Step" [wE, eE, mdE, dbE, rbE, abE, pbE, hbE, jE, kE, tE, rsE, cbE]
          mm)).costN? 0 lenv aenv
      = some (l3StepCost w3v e tv mdv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop3Step_defines
  rw [show f + 32 = f + 31 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 31) eenv hfind
        [wE, eE, mdE, dbE, rbE, abE, pbE, hbE, jE, kE, tE, rsE, cbE] hm,
      hparams, hbody,
      show f + 31 = f + 24 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 27) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cxCascade_elab_cost eenv lenv (f + 26) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (gLookupPP_elab_cost eenv lenv (f + 12) _ _ _ _ _ _ _ _ MapExpr.idM rfl
          (2 * w3v) (e + 2) tv tb haenv ?_ ?_ ?_ (by omega))
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (cost_embed eenv lenv (f + 26) _ _ _
            (gidneyModAddSub_elab_cost eenv lenv (f + 8) _ _ MapExpr.idM rfl e ?_))
          (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
            (mxDescending_elab_cost eenv lenv (f + 19) _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
            (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
              (cost_embed eenv lenv (f + 24) _ _ _
                (gidneyModAddBackRec_elab_cost eenv lenv f _ _ _ _ MapExpr.idM rfl e mdv ?_ ?_))
              (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
                (cxCascade_elab_cost eenv lenv (f + 21) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
                (cxCascade_elab_cost eenv lenv (f + 21) _ _ _ _ _ MapExpr.idM rfl
                  w3v ?_)))))))) ?_
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))).eval _ aenv = 2 * w3v
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE]
  · show (GExpr.add (.lit (eE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, heE]
  · show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv
    simpa using htE
  · show (GExpr.lit (eE.eval eenv aenv)).eval _ aenv = e + 1
    simpa using heE
  · show (GExpr.add (.lit (eE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, heE]
  · show (GExpr.lit (eE.eval eenv aenv)).eval _ aenv = e + 1
    simpa using heE
  · show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv
    simpa using hmdE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  -- ⚠ `show e + 1 + 1 = e + 2 from rfl` IS LOAD-BEARING, NOT COSMETIC.  `backCost (e+1) mdv`'s
  -- Clifford field is `2·popCount mdv (e+1+1) + …`; `omega` treats `popCount mdv (e+1+1)` and
  -- `popCount mdv (e+2)` as TWO UNRELATED ATOMS and the `clifford` conjunct — and only that one —
  -- becomes unprovable.  MEASURED: without this rewrite the build fails at exactly `refine_12`'s
  -- third component.
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, l3StepCost, cxCascadeCost,
      mxDescCost, backCost, lookupPPCost, Cost.mk.injEq, show e + 1 + 1 = e + 2 from rfl]
    and_intros <;> first | omega | trivial

/-! ### §22c THE SPEC HALF — THREE `define`s, ALL THREE STATED **GENERALLY**

⚠⚠ **STATED AT AN ARBITRARY `Ctx` AND ARBITRARY ARGUMENT `SExpr`s THE FIRST TIME.**  §19b and §20a
each had to RE-DERIVE a `Ctx`-pinned value lemma to spend it under a `Σ` binder; `gLoop3`'s
`cliffL3` is exactly `Σ j < WA−2 . Σ k < WB . cliffL3Step(…)`, so a pinned version of the three
below would have to be re-derived immediately.  They are general here, and `gLoop3Step`'s own
column is the INSTANCE. -/

/-- ★ RAIL-SHAPED: `cliffBack(bits, p)` at arbitrary arguments and an arbitrary context.  §12e's
    `cliffBack_evalF` is this at `gCtxB` and at literal fuel `64`; it cannot be spent under a
    binder. -/
theorem cliffBack_app_value (F : Nat) (c : Ctx) (bE pE : SExpr) (bv pv : Nat)
    (hb : SExpr.evalF gDefs (F + 2) c bE = ((bv : ℕ) : ℂ))
    (hp : SExpr.evalF gDefs (F + 2) c pE = ((pv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cliffBack" [bE, pE])
      = ((2 * popCount pv (bv + 1) + 14 * bv + 2 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffBack_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "cliffBack" "cliffBack" [bE, pE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["bits", "p"].zip ([bE, pE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars }
    with hc1
  have hb1 : c1.lookupVar "bits" = ((bv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hb]
  have hp1 : c1.lookupVar "p" = ((pv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hp]
  exact evalF_add_nat gDefs (F + 2) c1 _ _ (2 * popCount pv (bv + 1) + 14 * bv) 2
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * popCount pv (bv + 1)) (14 * bv)
      (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (gPopCountBelow_app_value F c1 (SExpr.add (.var "bits") (.lit 1)) (.var "p")
          (bv + 1) pv
          (evalF_add_nat gDefs (F + 1) c1 _ _ bv 1 (by rw [evalF_var_any, hb1])
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hp1])))
      (evalF_mul_nat gDefs (F + 2) c1 _ _ 14 bv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hb1])))
    (evalF_lit_any _ _ _ _)

theorem gToffL3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL3Step") = some ("toffL3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")])
          (SExpr.mul (.lit 2) (.var "ellW")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL3Step") = some ("measL3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")])
            (SExpr.mul (.lit 3) (.var "ellW")))
          (.lit 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL3Step") = some ("cliffL3Step", d)
      ∧ d.params = ["wW", "ellW", "md", "tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add (SExpr.mul (.lit 4) (.var "wW"))
                (SExpr.app "cliffLk"
                  [SExpr.mul (.lit 2) (.var "wW"),
                   SExpr.add (.var "ellW") (.lit 1), .var "tOff"]))
              (SExpr.app "cliffAdd" [SExpr.add (.var "ellW") (.lit 1)]))
            (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
          (SExpr.app "cliffBack" [.var "ellW", .var "md"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem toffL3Step_app_value (F : Nat) (c : Ctx) (wE eE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((wv : ℕ) : ℂ))
    (he : SExpr.evalF gDefs (F + 1) c eE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "toffL3Step" [wE, eE])
      = (((2 ^ (2 * wv) - 2 * wv - 1) + 2 * ev : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL3Step_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "toffL3Step" "toffL3Step" [wE, eE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, eE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, he]
  exact evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ (2 * wv) - 2 * wv - 1) (2 * ev)
    (toffLk_app_value F c1 _ (2 * wv)
      (evalF_mul_nat gDefs F c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hw1])))
    (evalF_mul_nat gDefs (F + 1) c1 _ _ 2 ev (evalF_lit_any _ _ _ _)
      (by rw [evalF_var_any, he1]))

theorem measL3Step_app_value (F : Nat) (c : Ctx) (wE eE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((wv : ℕ) : ℂ))
    (he : SExpr.evalF gDefs (F + 1) c eE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "measL3Step" [wE, eE])
      = (((2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev + 2 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL3Step_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "measL3Step" "measL3Step" [wE, eE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, eE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, he]
  exact evalF_add_nat gDefs (F + 1) c1 _ _ ((2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev) 2
    (evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ (2 * wv) - 2 * wv - 1) (3 * ev)
      (toffLk_app_value F c1 _ (2 * wv)
        (evalF_mul_nat gDefs F c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1])))
      (evalF_mul_nat gDefs (F + 1) c1 _ _ 3 ev (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, he1])))
    (evalF_lit_any _ _ _ _)

/-- ★★★★★ `cliffL3Step(wW, ellW, md, tOff)` AT ARBITRARY ARGUMENTS AND AN ARBITRARY CONTEXT, with
    the table read through `Ctx.arrs`.  Written at `ellW = e + 1` so that `cliffAdd(ellW+1)`'s
    ℕ-monus `14·(e+2) − 15` is honest without a side condition. -/
theorem cliffL3Step_app_value (F : Nat) (c : Ctx) (wE eE mE tE : SExpr)
    (wv e mv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 4) c wE = ((wv : ℕ) : ℂ))
    (he : SExpr.evalF gDefs (F + 4) c eE = (((e + 1 : ℕ)) : ℂ))
    (hm : SExpr.evalF gDefs (F + 4) c mE = ((mv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 4) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "cliffL3Step" [wE, eE, mE, tE])
      = (((l3StepCost wv e tv mv tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL3Step_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "cliffL3Step" "cliffL3Step" [wE, eE, mE, tE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW", "md", "tOff"].zip
        ([wE, eE, mE, tE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, he]
  have hm1 : c1.lookupVar "md" = ((mv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hm]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  -- ⚠ THE SAME SUB-EXPRESSION AT TWO FUELS.  `.add`/`.mul` do not spend fuel but `.app` does, so
  -- `ellW + 1` is read at `F + 3` inside `cliffLk`/`cliffAdd` and at `F + 4` inside `2·(ellW+1)`.
  -- One `have` cannot serve both; a fuel mismatch here is a TYPE error, not a wrong number.
  have he2 : SExpr.evalF gDefs (F + 3) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  have he3 : SExpr.evalF gDefs (F + 4) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  rw [evalF_add_nat gDefs (F + 4) c1 _ _
      (4 * wv + (lookupPPCost (2 * wv) (e + 2) tv tb).cliff + (14 * (e + 2) - 15)
        + 2 * (e + 2))
      (2 * popCount mv (e + 2) + 14 * (e + 1) + 2)
      (evalF_add_nat gDefs (F + 4) c1 _ _
        (4 * wv + (lookupPPCost (2 * wv) (e + 2) tv tb).cliff + (14 * (e + 2) - 15))
        (2 * (e + 2))
        (evalF_add_nat gDefs (F + 4) c1 _ _
          (4 * wv + (lookupPPCost (2 * wv) (e + 2) tv tb).cliff) (14 * (e + 2) - 15)
          (evalF_add_nat gDefs (F + 4) c1 _ _ (4 * wv)
            ((lookupPPCost (2 * wv) (e + 2) tv tb).cliff)
            (evalF_mul_nat gDefs (F + 4) c1 _ _ 4 wv (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw1]))
            (cliffLk_app_value F c1 _ _ _ (2 * wv) (e + 2) tv tb harr1
              (evalF_mul_nat gDefs (F + 3) c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw1]))
              he2 (by rw [evalF_var_any, ht1])))
          (cliffAdd_app_value (F + 3) c1 _ (e + 2) he2 (by omega)))
        (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he3))
      (cliffBack_app_value (F + 1) c1 _ _ (e + 1) mv
        (by rw [evalF_var_any, he1]) (by rw [evalF_var_any, hm1]))]
  -- ★ `congr 1` alone: `14·(ell+1) − 15` and `l3StepCost`'s `14·e + 13` are DEFEQ, because
  -- `Nat.mul` recurses on its second argument and `Nat.sub` peels 15 successors off `14·e + 28`.
  congr 1

/-! ### §22d THE CONTEXT AND THE THREE KEY LINES -/

noncomputable def gCtxL3S (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w3", w3), ("ell", ell), ("modulus", modulus), ("tOff", tOff)] with
    arrs := [("Tanf", fun j => ((tb j : ℕ) : ℂ))] }

theorem gCtxL3S_vars (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w3", ((w3 : ℕ) : ℂ)), ("ell", ((ell : ℕ) : ℂ))
      , ("modulus", ((modulus : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxL3S_arr (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxL3S]

theorem look_l3w (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "w3" = ((w3 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

theorem look_l3ell (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "ell" = ((ell : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

theorem look_l3md (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "modulus" = ((modulus : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

theorem look_l3t (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

/-! ### §22e ★★★★★★ **THE SIXTEENTH COLUMN, WELDED** -/

theorem gLoop3Step_resource_is_the_parse :
    gL3StepReq.resource =
      [ (ResKey.toffoli, .app "toffL3Step" [.var "w3", .var "ell"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL3Step" [.var "w3", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL3Step" [.var "w3", .var "ell"])
      , (ResKey.clifford,
          .app "cliffL3Step" [.var "w3", .var "ell", .var "modulus", .var "tOff"]) ] := rfl

/-- ★ FIVE keys, all five `specCostOK`-constrained, and **no hypothesis at all on the SPEC side**:
    every `define` in the three lines is additive except `cliffAdd(ell+1)`, whose monus
    `14·(e+2) − 15` is non-negative for every `e`. -/
theorem gLoop3Step_R_count_parsed (dim w3 e mdv tv : Nat) (tb : Nat → Nat) :
    specCostOK gL3StepReq gDefs 64 (gCtxL3S dim w3 (e + 1) mdv tv tb)
      (l3StepCost w3 e tv mdv tb) := by
  intro key val hmem
  rw [gLoop3Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hw : SExpr.evalF gDefs 63 (gCtxL3S dim w3 (e + 1) mdv tv tb) (SExpr.var "w3")
      = ((w3 : ℕ) : ℂ) := by rw [evalF_var_any, look_l3w]
  have he : SExpr.evalF gDefs 63 (gCtxL3S dim w3 (e + 1) mdv tv tb) (SExpr.var "ell")
      = (((e + 1 : ℕ)) : ℂ) := by rw [evalF_var_any, look_l3ell]
  have htoff : SExpr.evalF gDefs 64 (gCtxL3S dim w3 (e + 1) mdv tv tb)
      (.app "toffL3Step" [.var "w3", .var "ell"])
      = (((l3StepCost w3 e tv mdv tb).toff : ℕ) : ℂ) := by
    simp only [l3StepCost]
    exact toffL3Step_app_value 62 _ _ _ w3 (e + 1) hw he
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).toff) htoff
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    simp only [l3StepCost]
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).rot) ?_
    rw [evalF_lit_any]
    simp [l3StepCost]
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).meas) ?_
    simp only [l3StepCost]
    exact measL3Step_app_value 62 _ _ _ w3 (e + 1) hw he
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).cliff) ?_
    exact cliffL3Step_app_value 59 _ _ _ _ _ w3 e mdv tv tb
      (gCtxL3S_arr dim w3 (e + 1) mdv tv tb)
      (by rw [evalF_var_any, look_l3w]) (by rw [evalF_var_any, look_l3ell])
      (by rw [evalF_var_any, look_l3md]) (by rw [evalF_var_any, look_l3t])

/-- ★★★★★★ **`gLoop3Step`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, at a REAL
    table on both channels.  ⚠ `1 ≤ w3` is spent on the CIRCUIT half only (`lookupPP`'s `1 ≤ a`);
    `ell = e + 1` is the block's own `2 ≤ ell` weakened to what the two adders actually need. -/
theorem gLoop3Step_R_count_parsed_holds (dim w3v e mdv tv : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hwE : wE.eval env [("Tanf", tb)] = w3v) (heE : eE.eval env [("Tanf", tb)] = e + 1)
    (hmdE : mdE.eval env [("Tanf", tb)] = mdv) (htE : tE.eval env [("Tanf", tb)] = tv)
    (hw : 1 ≤ w3v) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 32) env
        (Circ.call "gLoop3Step" [wE, eE, mdE, dbE, rbE, abE, pbE, hbE, jE, kE, tE, rsE, cbE] mm))
      gL3StepReq gDefs 64 (gCtxL3S dim w3v (e + 1) mdv tv tb) :=
  Meaning.SpecCost.intro
    (gLoop3Step_elab_cost env env off wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE mm hm
      w3v e mdv tv tb haenv hwE heE hmdE htE hw)
    (gLoop3Step_R_count_parsed dim w3v e mdv tv tb)

/-- ⚠ ANTI-VACUITY, **INSIDE `gLoop3Step`'s OWN `requires`**, EVERY CONJUNCT CHECKED NUMERICALLY at
    `w3 = 2, ell = 2, modulus = 3, dlogBase = 0, resBase = 4, addrBase = 12, ppBase = 16,
    helpBase = 0, j = 2, k = 0, tOff = 0, rslot = 18, cb = 0`, with `W3a = 3`, `W3b = 1`,
    `dim = 256`, `recTop = 64`:
      `2 ≤ ell`                              → `2 ≤ 2`               ✓
      `0 < w3`                               → `0 < 2`               ✓
      `2 ≤ modulus`                          → `2 ≤ 3`               ✓
      `2 ≤ j`                                → `2 ≤ 2`               ✓
      `j < W3a`                              → `2 < 3`               ✓
      `k < W3b`                              → `0 < 1`               ✓
      `cb + 2^(2w3) − 2w3 + 3·ell ≤ rslot`   → `0+16−4+6 = 18 ≤ 18`  ✓
      `dlogBase ≤ helpBase`                  → `0 ≤ 0`               ✓
      `helpBase + 3(ell+2) ≤ addrBase`       → `0+12 = 12 ≤ 12`      ✓
      `addrBase + 2w3 ≤ ppBase`              → `12+4 = 16 ≤ 16`      ✓
      `ppBase + 2^(2w3) ≤ dim`               → `16+16 = 32 ≤ 256`    ✓
      `cb + 2^(2w3) − 2w3 + 3·ell ≤ recTop`  → `18 ≤ 64`             ✓
      `rslot < recTop`                       → `18 < 64`             ✓
      `recTop ≤ dim`                         → `64 ≤ 256`            ✓ -/
theorem gLoop3Step_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 32) []
        (Circ.call "gLoop3Step"
          [.lit 2, .lit 2, .lit 3, .lit 0, .lit 4, .lit 12, .lit 16, .lit 0, .lit 2, .lit 0,
           .lit 0, .lit 18, .lit 0] MapExpr.idM))
      gL3StepReq gDefs 64 (gCtxL3S 256 2 2 3 0 (fun i => i)) :=
  gLoop3Step_R_count_parsed_holds 256 2 1 3 0 (fun i => i) [] 0
    (.lit 2) (.lit 2) (.lit 3) (.lit 0) (.lit 4) (.lit 12) (.lit 16) (.lit 0) (.lit 2) (.lit 0)
    (.lit 0) (.lit 18) (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl (by norm_num)

/-- ★ …and the witness prices to a NONZERO vector on FOUR of the five keys — `toffoli 15`,
    `t 105`, `clifford 164`, `meas 19`.  The `164` is `8 + 89 + 27 + 6 + 34`: four `cxCascade(2)`,
    one `lookupPP(4, 3)` reading a REAL table, one `cliffAdd(3)`, one `mxDescending(3)` and one
    `cliffBack(2, 3)`. -/
theorem gLoop3Step_witness_cost_is_nonzero :
    l3StepCost 2 1 0 3 (fun i => i) = { t := 105, toff := 15, cliff := 164, meas := 19 } := by
  simp only [l3StepCost, lookupPPCost, cxTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ⚠⚠ AND THE TABLE IS LOAD-BEARING: with the EMPTY table the `clifford` key drops by
    `Σ_{s<16} popCount(s, 3) = 24`.  A table-blind column would be green at both. -/
theorem gLoop3Step_column_is_not_table_blind :
    (l3StepCost 2 1 0 3 (fun i => i)).cliff = 164
  ∧ (l3StepCost 2 1 0 3 (fun _ => 0)).cliff = 140 := by
  constructor <;> · simp only [l3StepCost, lookupPPCost, cxTableN]; decide

/-- ⚠⚠ AND THE MODULUS IS LOAD-BEARING TOO — `popCount 3 3 = 2` vs `popCount 7 3 = 3`, so the two
    columns differ by exactly `2`. -/
theorem l3StepCost_moves_with_modulus :
    (l3StepCost 2 1 0 3 (fun i => i)).cliff = 164
  ∧ (l3StepCost 2 1 0 7 (fun i => i)).cliff = 166 := by
  constructor <;> · simp only [l3StepCost, lookupPPCost, cxTableN]; decide

theorem gLoop3Step_unelaborated_call_refuses_to_price (env : VarEnv) (tb : Nat → Nat) :
    Circ.cost? env [("Tanf", tb)]
      (Circ.call "gLoop3Step"
        [.lit 2, .lit 2, .lit 3, .lit 0, .lit 4, .lit 12, .lit 16, .lit 0, .lit 2, .lit 0,
         .lit 0, .lit 18, .lit 0] MapExpr.idM) = none :=
  rfl

/-! ## §23 ★★★★★★ `gLoop3` — THE SEVENTEENTH COLUMN, AND THE FIRST **NESTED** LOOP

★ PRE-FLIGHT FIRST: `--pin ell=16,W3b=8,w3=2` (the block's `pAt(i) ≤ 2^ell` forces `ell ≥ 16`,
`ell ≤ W3b·w3` then forces `W3b ≥ 8`).  **AGREES on all five keys at `W3a = 2, 3, 4`** —
toffoli `11 / 355 / 699`, clifford `114 / 4951 / 9788`, meas `28 / 533 / 1038`.  ⚠ `W3a = 2` is the
DEGENERATE point (both loops run zero trips); `W3a = 3` and `4` are the live ones, and they are what
makes this measurement worth anything.

★ THE SHAPE IS `head ⨾ head ⨾ head ⨾ (for j) ⨾ tail`, which is why neither §15a's
`cost_call_forRange_sum_bdd` nor §17a's `cost_call_head_forRange_sum_bdd` fits: there is a TAIL as
well as a head.  **That is not a missing rule** — `Grover.cost_seq` composes the two `for`s with the
four straight-line statements directly, and §15a's bounded rule is applied twice, once per loop
level.  ⚠ The bounded form is REQUIRED at BOTH levels: `gLoop3Step`'s own `requires` is `2 ≤ j`, so
a `∀ k` cell hypothesis is unsatisfiable at `j < 2` for exactly the reason §15b measures.

⚠⚠ THE OUTER LOOP RUNS `j = 2 … W3a−1`, so trip `u` is `j = 2 + u` on the CIRCUIT side while
`cliffL3`'s Σ index is `j` with the cube written `(j+2)·WB + k`.  `2 + u` and `u + 2` are the same
number and DIFFERENT TERMS; `l3InnerT` below fixes ONE spelling so the table argument is one atom on
both channels.  A `Σ` whose body's table offset differs by an association is a `cxTableN` atom
mismatch, not an arithmetic one, and `omega` cannot see through it.
-/

qparmspec_def gL3Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop3"

/-! ### §23a `accYSwapG` — THREE CASCADES, `3·bits` CLIFFORDS -/

theorem accYSwapG_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "accYSwapG" = some d
      ∧ d.params = ["bits", "aBase", "aStride", "yBase", "yStride"]
      ∧ d.body =
          Circ.seq
            (Circ.call "cxCascade"
              [.var "bits", .var "aStride", .var "aBase", .var "yStride", .var "yBase"]
              MapExpr.idM)
            (Circ.seq
              (Circ.call "cxCascade"
                [.var "bits", .var "yStride", .var "yBase", .var "aStride", .var "aBase"]
                MapExpr.idM)
              (Circ.call "cxCascade"
                [.var "bits", .var "aStride", .var "aBase", .var "yStride", .var "yBase"]
                MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem accYSwapG_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE abE asE ybE ysE : GExpr) (m : MapExpr) (hm : m.isId = true) (bv : Nat)
    (hbE : bE.eval eenv aenv = bv) :
    (elabAt gGadgets aenv (f + 6) eenv
        (Circ.call "accYSwapG" [bE, abE, asE, ybE, ysE] m)).costN? 0 lenv aenv
      = some { cliff := 3 * bv } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := accYSwapG_defines
  rw [show f + 6 = f + 5 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 5) eenv hfind [bE, abE, asE, ybE, ysE] hm,
      hparams, hbody, show f + 5 = f + 3 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 1) _ _ _ _ _ MapExpr.idM rfl bv ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cxCascade_elab_cost eenv lenv f _ _ _ _ _ MapExpr.idM rfl bv ?_)
      (cxCascade_elab_cost eenv lenv f _ _ _ _ _ MapExpr.idM rfl bv ?_))) ?_
  · show (GExpr.lit (bE.eval eenv aenv)).eval _ aenv = bv
    simpa using hbE
  · show (GExpr.lit (bE.eval eenv aenv)).eval _ aenv = bv
    simpa using hbE
  · show (GExpr.lit (bE.eval eenv aenv)).eval _ aenv = bv
    simpa using hbE
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, cxCascadeCost,
      Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §23b THE PARSE PIN

⚠ THE FOUR LONG SLOT EXPRESSIONS ARE `∃`-ABSTRACTED, AND THAT IS A CORRECTNESS DEVICE, NOT
LAZINESS.  `Circ.costN?` prices by CONSTRUCTOR and never by slot, so the record-band arguments of
`gLoop3Step`, `mxDescending` and `mzDescending` cannot move any number below.  Writing them out
would put ~80 lines of hand-transcribed `GExpr` between the reader and the four arguments that DO
matter — `2·w3`, `ell+1`, `modulus` and the table offset — and every one of those 80 lines is a
place a `rfl` pin can be wrong in a way that still builds.  The `∃` says exactly what is claimed:
the body has this shape for SOME slot expressions, and the price does not depend on which. -/

theorem gLoop3_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop3" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "tOff", "recBase", "cb"]
      ∧ ∃ rsE csE mxE mzE : GExpr, d.body =
          Circ.seq
            (Circ.call "cxCascade"
              [GExpr.mul (.lit 2) (.var "w3"), .lit 3, GExpr.add (.var "dlogBase") (.lit 1),
               .lit 1, .var "addrBase"] MapExpr.idM)
            (Circ.seq
              (Circ.call "lookupPP"
                [GExpr.mul (.lit 2) (.var "w3"), GExpr.add (.var "ell") (.lit 1),
                 .var "addrBase", .var "ppBase", GExpr.add (.var "resBase") (.lit 1), .lit 3,
                 .var "tOff", .var "cb"] MapExpr.idM)
              (Circ.seq
                (Circ.call "cxCascade"
                  [GExpr.mul (.lit 2) (.var "w3"), .lit 3, GExpr.add (.var "dlogBase") (.lit 1),
                   .lit 1, .var "addrBase"] MapExpr.idM)
                (Circ.seq
                  (Circ.forRange "j" (.lit 2) (.var "W3a")
                    (Circ.seq
                      (Circ.forRange "k" (.lit 0) (.var "W3b")
                        (Circ.call "gLoop3Step"
                          [.var "w3", .var "ell", .var "modulus", .var "dlogBase", .var "resBase",
                           .var "addrBase", .var "ppBase", .var "helpBase", .var "j", .var "k",
                           GExpr.add
                             (GExpr.add (.var "tOff")
                               (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3"))))
                             (GExpr.mul
                               (GExpr.add (GExpr.mul (.var "j") (.var "W3b")) (.var "k"))
                               (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3")))),
                           rsE, csE] MapExpr.idM))
                      (Circ.seq
                        (Circ.call "accYSwapG"
                          [GExpr.add (.var "ell") (.lit 1), GExpr.add (.var "resBase") (.lit 1),
                           .lit 3, GExpr.add (.var "helpBase") (.lit 1), .lit 3] MapExpr.idM)
                        (Circ.call "mxDescending"
                          [GExpr.add (.var "ell") (.lit 1), GExpr.add (.var "helpBase") (.lit 1),
                           .lit 3, mxE] MapExpr.idM))))
                  (Circ.call "mzDescending"
                    [GExpr.add (.var "ell") (.lit 1), GExpr.add (.var "helpBase") (.lit 1),
                     .lit 3, mzE] MapExpr.idM)))) :=
  ⟨_, rfl, rfl, _, _, _, _, rfl⟩

/-! ### §23c THE THREE-LEVEL LEDGER -/

/-- ★ the TABLE OFFSET of inner step `(u, v)`, spelled ONCE.  Outer trip `u` is `j = u + 2`. -/
def l3InnerT (w3 W3b tv u v : Nat) : Nat :=
  tv + 2 ^ (2 * w3) + ((u + 2) * W3b + v) * 2 ^ (2 * w3)

def l3Inner (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u v : Nat) : Cost :=
  l3StepCost w3 e (l3InnerT w3 W3b tv u v) md tb

/-- ★ outer trip `u`: `W3b` inner steps, one `accYSwapG(ell+1)` = `3·(ell+1)` Cliffords, and one
    `mxDescending(ell+1)` = `2·(ell+1)` Cliffords and `ell+1` measurements. -/
def l3Trip (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) : Cost :=
  { t     := ∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).t
  , toff  := ∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).toff
  , cliff := (∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff)
             + 3 * (e + 2) + 2 * (e + 2)
  , rot   := ∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).rot
  , meas  := (∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).meas) + (e + 2) }

def l3Total (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) : Cost :=
  { t     := (lookupPPCost (2 * w3) (e + 2) tv tb).t
             + ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).t
  , toff  := (lookupPPCost (2 * w3) (e + 2) tv tb).toff
             + ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).toff
  , cliff := 2 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff + 2 * w3
             + (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).cliff) + (e + 2)
  , rot   := ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).rot
  , meas  := (lookupPPCost (2 * w3) (e + 2) tv tb).meas
             + (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).meas) + (e + 2) }

/-! ### §23d THE CIRCUIT HALF

⚠ FIVE DISTINCT FUELS, COMPUTED FROM THE PARSE.  The body is `A ⨾ (B ⨾ (C ⨾ (LOOP ⨾ D)))`, so
`A` sits at `F₀−1`, `B` at `F₀−2`, `C` at `F₀−3`, and `LOOP` and `D` share `F₀−4`.  The outer
`for` spends one more, its cell one, the inner `for` one, and `gLoop3Step` demands `32`
(§22) ⇒ `F₀ − 4 ≥ 35`, i.e. `F₀ = f + 39` and the call `f + 40`. -/

/-- ★ RAIL MATERIAL — `elab_forRange` + §15a, for a `for` that is NOT the whole body of a call.
    ⚠ IT EXISTS BECAUSE `rw` IS SYNTACTIC AND `Circ.substE` IS NOT.  `elab_call_idM` leaves the body
    as `Circ.substE σ (Circ.forRange …)`, which `rw [elab_forRange]` cannot see through even though
    the two are DEFEQ; `refine` against this lemma can, because it unifies up to reduction.  No new
    induction — `cost_unrollAsc_sum_bdd` does all the work. -/
theorem cost_forRange_sum_bdd {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (v : String) (lo hi : GExpr) (cell : Circ) (x : Nat → Cost) (nv : Nat)
    (hn : hi.eval eenv aenv - lo.eval eenv aenv = nv)
    (hcell : ∀ k, k < nv →
      (elabAt gGadgets aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
        = some (x k)) :
    (elabAt gGadgets aenv (f + 1) eenv (Circ.forRange v lo hi cell)).costN? 0 lenv aenv
      = some { t     := ∑ k ∈ Finset.range nv, (x k).t
             , toff  := ∑ k ∈ Finset.range nv, (x k).toff
             , cliff := ∑ k ∈ Finset.range nv, (x k).cliff
             , rot   := ∑ k ∈ Finset.range nv, (x k).rot
             , meas  := ∑ k ∈ Finset.range nv, (x k).meas } := by
  rw [FormalRV.QParam.elab_forRange gGadgets aenv f eenv v lo hi cell, hn]
  exact cost_unrollAsc_sum_bdd lenv aenv 0 x nv hcell

/-! ⚠⚠ **THE ARGUMENTS ARE LITERALS HERE, AND THAT IS A DELIBERATE NARROWING.**  §21's `gLoop1`
column is stated at arbitrary argument `GExpr`s because `gLoop1` is CALLED under a binder (from
`tailAfterPrimes` and from `gOnePrime`).  `gLoop3`'s own column is not: what a caller needs from it
is the ledger, and what this file needs from it is a welded column at a point its `requires`
admits.  Stating it at `.lit` arguments removes ~40 `x.eval eenv aenv = v` side conditions whose
only content is `rfl`.  ★ The lemma that DOES get spent under a binder — `gLoop3Step_elab_cost`,
§22 — is fully general, and that is the one the two loop levels below apply. -/
set_option maxHeartbeats 1000000 in
theorem gLoop3_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv rcv cbv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb)) (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 40) eenv
        (Circ.call "gLoop3"
          [.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit rcv, .lit cbv] mm)).costN? 0 lenv aenv
      = some (l3Total w3v W3av W3bv e tv mdv tb) := by
  obtain ⟨d, hfind, hparams, rsE, csE, mxE, mzE, hbody⟩ := gLoop3_defines
  rw [show f + 40 = f + 39 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 39) eenv hfind
        [GExpr.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv,
         .lit abv, .lit pbv, .lit hbv, .lit tv, .lit rcv, .lit cbv] hm,
      hparams, hbody]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 35) _ _ _ _ _ MapExpr.idM rfl (2 * w3v) rfl)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gLookupPP_elab_cost eenv lenv (f + 21) _ _ _ _ _ _ _ _ MapExpr.idM rfl
        (2 * w3v) (e + 2) tv tb haenv rfl rfl rfl (by omega))
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (cxCascade_elab_cost eenv lenv (f + 33) _ _ _ _ _ MapExpr.idM rfl (2 * w3v) rfl)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (cost_forRange_sum_bdd eenv lenv (f + 34) _ _ _ _
            (l3Trip w3v e W3bv tv mdv tb) (W3av - 2) rfl ?_)
          (mzDescending_elab_cost eenv lenv (f + 29) _ _ _ _ MapExpr.idM rfl (e + 2) rfl))))) ?_
  · -- ★ OUTER TRIP `u`: `j = 2 + u`.  Inner loop, then `accYSwapG`, then `mxDescending`.
    intro u _
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cost_forRange_sum_bdd (("j", (2 : Nat) + u) :: eenv) lenv (f + 32) _ _ _ _
        (l3Inner w3v e W3bv tv mdv tb u) W3bv rfl ?_)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (accYSwapG_elab_cost (("j", (2 : Nat) + u) :: eenv) lenv (f + 26) _ _ _ _ _
          MapExpr.idM rfl (e + 2) rfl)
        (mxDescending_elab_cost (("j", (2 : Nat) + u) :: eenv) lenv (f + 25) _ _ _ _
          MapExpr.idM rfl (e + 2) rfl))) ?_
    · -- ★ INNER TRIP `v`: the table offset is the ONLY argument that moves.
      intro v _
      refine gLoop3Step_elab_cost (("k", (0 : Nat) + v) :: ("j", (2 : Nat) + u) :: eenv) lenv f
        _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
        w3v e mdv (l3InnerT w3v W3bv tv u v) tb haenv rfl rfl rfl ?_ hw
      show (GExpr.add
              (GExpr.add (.lit tv) (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit w3v))))
              (GExpr.mul (GExpr.add (GExpr.mul (.var "j") (.lit W3bv)) (.var "k"))
                (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit w3v))))).eval
            (("k", (0 : Nat) + v) :: ("j", (2 : Nat) + u) :: eenv) aenv
          = l3InnerT w3v W3bv tv u v
      -- ⚠ `"k" == "j"` DOES NOT REDUCE UNDER `simp only` WITHOUT BEING NAMED.  The `.var "j"`
      -- lookup walks past the `"k"` binding, and the `List.find?` match stays stuck otherwise.
      have hkj : (("k" : String) == "j") = false := by decide
      simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
        hkj, l3InnerT]
      ring
    · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, l3Trip, mxDescCost,
        Cost.mk.injEq]
      and_intros <;> first | omega | trivial
  -- ⚠ `lookupPPCost` IS IN THE SIMP SET FOR THE `rot` KEY AND NOTHING ELSE.  `omega` does not
  -- reduce a structure projection, so `(lookupPPCost …).rot` stays an OPAQUE ATOM and the `rot`
  -- conjunct — `0 + (atom + (0 + (Σ + 0))) = Σ` — becomes unprovable.  MEASURED.
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, l3Total, cxCascadeCost,
      mzDescCost, lookupPPCost, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §23e THE LEDGER REDUCTIONS

★ THREE OF THE FIVE KEYS DO NOT SEE THE TABLE AT ALL, so their Σs collapse to products.  The
`clifford` key does, and its double Σ is kept as a double Σ — that is the whole content of the
column. -/

theorem l3Trip_toff (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) :
    (l3Trip w3 e W3b tv md tb u).toff
      = W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)) := by
  show (∑ _v ∈ Finset.range W3b, (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))) = _
  simp

theorem l3Trip_t (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) :
    (l3Trip w3 e W3b tv md tb u).t
      = W3b * (7 * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))) := by
  show (∑ _v ∈ Finset.range W3b, 7 * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))) = _
  simp

theorem l3Trip_rot (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) :
    (l3Trip w3 e W3b tv md tb u).rot = 0 := by
  show (∑ _v ∈ Finset.range W3b, (0 : Nat)) = 0
  simp

theorem l3Trip_meas (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) :
    (l3Trip w3 e W3b tv md tb u).meas
      = W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 2) := by
  show (∑ _v ∈ Finset.range W3b, (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)) + (e + 2) = _
  simp

theorem l3Total_toff (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).toff
      = 2 ^ (2 * w3) - 2 * w3 - 1
        + (W3a - 2) * W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)) := by
  show (lookupPPCost (2 * w3) (e + 2) tv tb).toff
      + ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).toff = _
  rw [Finset.sum_congr rfl (fun u _ => l3Trip_toff w3 e W3b tv md tb u)]
  simp only [lookupPPCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem l3Total_t (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).t = 7 * (l3Total w3 W3a W3b e tv md tb).toff := by
  show (lookupPPCost (2 * w3) (e + 2) tv tb).t
      + ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).t = _
  rw [Finset.sum_congr rfl (fun u _ => l3Trip_t w3 e W3b tv md tb u), l3Total_toff]
  simp only [lookupPPCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem l3Total_rot (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).rot = 0 := by
  show (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).rot) = 0
  rw [Finset.sum_congr rfl (fun u _ => l3Trip_rot w3 e W3b tv md tb u)]
  simp

theorem l3Total_meas (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).meas
      = 2 ^ (2 * w3) - 2 * w3 - 1
        + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
        + (e + 1) + 1 := by
  show (lookupPPCost (2 * w3) (e + 2) tv tb).meas
      + (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).meas) + (e + 2) = _
  rw [Finset.sum_congr rfl (fun u _ => l3Trip_meas w3 e W3b tv md tb u)]
  simp only [lookupPPCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- ★ THE ONLY KEY WHOSE Σ SURVIVES.  `Finset.sum_add_distrib` splits the per-trip
    `accYSwapG + mxDescending` constant off the table-dependent double sum. -/
theorem l3Total_cliff (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).cliff
      = 4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
        + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
             (l3Inner w3 e W3b tv md tb u v).cliff)
        + (W3a - 2) * 5 * (e + 1 + 1) + (e + 1) + 1 := by
  show 2 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff + 2 * w3
      + (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).cliff) + (e + 2) = _
  rw [Finset.sum_congr rfl (fun u _ => show (l3Trip w3 e W3b tv md tb u).cliff
        = (∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff) + 5 * (e + 2) from by
      show (∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff)
          + 3 * (e + 2) + 2 * (e + 2) = _
      ring),
      Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-! ### §23f THE SPEC HALF -/

/-- ★ RAIL-SHAPED: `evalF_sum_nat` with the `List.sum` already converted to a `Finset.sum`. -/
theorem evalF_sum_fin (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr)
    (n : Nat) (g : Nat → Nat) (hn : toN (SExpr.evalF gDefs f c bd) = n)
    (hpt : ∀ j, j < n → SExpr.evalF gDefs f (c.withVar v ((j : ℕ) : ℂ)) bo = ((g j : ℕ) : ℂ)) :
    SExpr.evalF gDefs f c (.sum v bd bo) = ((∑ j ∈ Finset.range n, g j : ℕ) : ℂ) := by
  rw [evalF_sum_nat gDefs f c v bd bo n g hn hpt, Meaning.sum_map_range_eq_finset_sum]

noncomputable def gCtxL3 (dim w3 W3a W3b ell modulus tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", modulus),
       ("tOff", tOff)] with
    arrs := [("Tanf", fun j => ((tb j : ℕ) : ℂ))] }

theorem gCtxL3_vars (dim w3 W3a W3b ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3 dim w3 W3a W3b ell modulus tOff tb).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w3", ((w3 : ℕ) : ℂ)), ("W3a", ((W3a : ℕ) : ℂ))
      , ("W3b", ((W3b : ℕ) : ℂ)), ("ell", ((ell : ℕ) : ℂ))
      , ("modulus", ((modulus : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxL3_arr (dim w3 W3a W3b ell modulus tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxL3 dim w3 W3a W3b ell modulus tOff tb).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxL3]

theorem gToffL3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL3") = some ("toffL3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")])
          (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.var "WB"))
            (SExpr.app "toffL3Step" [.var "wW", .var "ellW"])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL3") = some ("measL3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")])
              (SExpr.mul (SExpr.sub (.var "WA") (.lit 2))
                (SExpr.add
                  (SExpr.add
                    (SExpr.mul (.var "WB") (SExpr.app "measL3Step" [.var "wW", .var "ellW"]))
                    (.var "ellW"))
                  (.lit 1))))
            (.var "ellW"))
          (.lit 1) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL3") = some ("cliffL3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW", "md", "tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add (SExpr.mul (.lit 4) (.var "wW"))
                  (SExpr.app "cliffLk"
                    [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
                     .var "tOff"]))
                (SExpr.sum "j" (SExpr.sub (.var "WA") (.lit 2))
                  (SExpr.sum "k" (.var "WB")
                    (SExpr.app "cliffL3Step"
                      [.var "wW", .var "ellW", .var "md",
                       SExpr.add
                         (SExpr.add (.var "tOff")
                           (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))
                         (SExpr.mul
                           (SExpr.add
                             (SExpr.mul (SExpr.add (.var "j") (.lit 2)) (.var "WB"))
                             (.var "k"))
                           (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))]))))
              (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.lit 5))
                (SExpr.add (.var "ellW") (.lit 1))))
            (.var "ellW"))
          (.lit 1) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem toffL3_evalF (dim w3 W3a W3b e md tv : Nat) (tb : Nat → Nat) (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxL3 dim w3 W3a W3b (e + 1) md tv tb)
        (.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((l3Total w3 W3a W3b e tv md tb).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL3_lookup
  set c0 : Ctx := gCtxL3 dim w3 W3a W3b (e + 1) md tv tb with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "toffL3" "toffL3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWA : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWB : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hell : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  rw [evalF_add_nat gDefs 63 c1 _ _ (2 ^ (2 * w3) - 2 * w3 - 1)
      ((W3a - 2) * W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)))
      (toffLk_app_value 62 c1 _ (2 * w3)
        (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw])))
      (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * W3b)
        (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))
        (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) W3b
          (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA])
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hWB]))
        (toffL3Step_app_value 61 c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw])
          (by rw [evalF_var_any, hell])))]
  rw [l3Total_toff]

set_option maxHeartbeats 1000000 in
theorem measL3_evalF (dim w3 W3a W3b e md tv : Nat) (tb : Nat → Nat) (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxL3 dim w3 W3a W3b (e + 1) md tv tb)
        (.app "measL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((l3Total w3 W3a W3b e tv md tb).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL3_lookup
  set c0 : Ctx := gCtxL3 dim w3 W3a W3b (e + 1) md tv tb with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "measL3" "measL3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWA : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWB : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hell : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  rw [evalF_add_nat gDefs 63 c1 _ _
      (2 ^ (2 * w3) - 2 * w3 - 1
        + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
        + (e + 1)) 1
      (evalF_add_nat gDefs 63 c1 _ _
        (2 ^ (2 * w3) - 2 * w3 - 1
          + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1))
        (e + 1)
        (evalF_add_nat gDefs 63 c1 _ _ (2 ^ (2 * w3) - 2 * w3 - 1)
          ((W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1))
          (toffLk_app_value 62 c1 _ (2 * w3)
            (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw])))
          (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2)
            (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
            (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA])
              (evalF_lit_any _ _ _ _))
            (evalF_add_nat gDefs 63 c1 _ _
              (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1)) 1
              (evalF_add_nat gDefs 63 c1 _ _
                (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)) (e + 1)
                (evalF_mul_nat gDefs 63 c1 _ _ W3b
                  (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)
                  (by rw [evalF_var_any, hWB])
                  (measL3Step_app_value 61 c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw])
                    (by rw [evalF_var_any, hell])))
                (by rw [evalF_var_any, hell]))
              (evalF_lit_any _ _ _ _))))
        (by rw [evalF_var_any, hell]))
      (evalF_lit_any _ _ _ _)]
  rw [l3Total_meas]

set_option maxHeartbeats 4000000 in
theorem cliffL3_evalF (dim w3 W3a W3b e md tv : Nat) (tb : Nat → Nat) (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxL3 dim w3 W3a W3b (e + 1) md tv tb)
        (.app "cliffL3"
          [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "tOff"])
      = (((l3Total w3 W3a W3b e tv md tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL3_lookup
  set c0 : Ctx := gCtxL3 dim w3 W3a W3b (e + 1) md tv tb with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "cliffL3" "cliffL3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell", SExpr.var "modulus",
         SExpr.var "tOff"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW", "md", "tOff"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell", SExpr.var "modulus",
          SExpr.var "tOff"].map (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1, hc0]; exact gCtxL3_arr dim w3 W3a W3b (e + 1) md tv tb
  -- ★ THE DOUBLE Σ, ONE LEVEL AT A TIME.
  have hsum : SExpr.evalF gDefs 63 c1
      (SExpr.sum "j" (SExpr.sub (.var "WA") (.lit 2))
        (SExpr.sum "k" (.var "WB")
          (SExpr.app "cliffL3Step"
            [.var "wW", .var "ellW", .var "md",
             SExpr.add
               (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))
               (SExpr.mul
                 (SExpr.add (SExpr.mul (SExpr.add (.var "j") (.lit 2)) (.var "WB")) (.var "k"))
                 (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
      = ((∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
            (l3Inner w3 e W3b tv md tb u v).cliff : ℕ) : ℂ) := by
    refine evalF_sum_fin 63 c1 "j" _ _ (W3a - 2)
      (fun u => ∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff) ?_ ?_
    · rw [evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
        (evalF_lit_any _ _ _ _)]
      exact toN_of_natCast _
    · intro u _
      set c2 : Ctx := c1.withVar "j" ((u : ℕ) : ℂ) with hc2
      have hw2 : c2.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
      have hWB2 : c2.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hWB1]; simp [Ctx.lookupVar]
      have hell2 : c2.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hell1]; simp [Ctx.lookupVar]
      have hmd2 : c2.lookupVar "md" = ((md : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hmd1]; simp [Ctx.lookupVar]
      have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
      have hj2 : c2.lookupVar "j" = ((u : ℕ) : ℂ) := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have harr2 : ∀ j, c2.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr1 j
      refine evalF_sum_fin 63 c2 "k" _ _ W3b
        (fun v => (l3Inner w3 e W3b tv md tb u v).cliff) ?_ ?_
      · rw [evalF_var_any, hWB2]; exact toN_of_natCast _
      · intro v _
        set c3 : Ctx := c2.withVar "k" ((v : ℕ) : ℂ) with hc3
        have hw3 : c3.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hw2]; simp [Ctx.lookupVar]
        have hWB3 : c3.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hWB2]; simp [Ctx.lookupVar]
        have hell3 : c3.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hell2]; simp [Ctx.lookupVar]
        have hmd3 : c3.lookupVar "md" = ((md : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hmd2]; simp [Ctx.lookupVar]
        have ht3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← ht2]; simp [Ctx.lookupVar]
        have hj3 : c3.lookupVar "j" = ((u : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hj2]; simp [Ctx.lookupVar]
        have hk3 : c3.lookupVar "k" = ((v : ℕ) : ℂ) := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        have harr3 : ∀ j, c3.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr2 j
        have hpow : SExpr.evalF gDefs 62 c3
            (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))
            = ((2 ^ (2 * w3) : ℕ) : ℂ) :=
          evalF_pow_nat gDefs 62 c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
            (evalF_mul_nat gDefs 62 c3 _ _ 2 w3 (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw3]))
        exact cliffL3Step_app_value 58 c3 _ _ _ _ w3 e md (l3InnerT w3 W3b tv u v) tb harr3
          (by rw [evalF_var_any, hw3]) (by rw [evalF_var_any, hell3])
          (by rw [evalF_var_any, hmd3])
          (evalF_add_nat gDefs 62 c3 _ _ (tv + 2 ^ (2 * w3))
            (((u + 2) * W3b + v) * 2 ^ (2 * w3))
            (evalF_add_nat gDefs 62 c3 _ _ tv (2 ^ (2 * w3))
              (by rw [evalF_var_any, ht3]) hpow)
            (evalF_mul_nat gDefs 62 c3 _ _ ((u + 2) * W3b + v) (2 ^ (2 * w3))
              (evalF_add_nat gDefs 62 c3 _ _ ((u + 2) * W3b) v
                (evalF_mul_nat gDefs 62 c3 _ _ (u + 2) W3b
                  (evalF_add_nat gDefs 62 c3 _ _ u 2 (by rw [evalF_var_any, hj3])
                    (evalF_lit_any _ _ _ _))
                  (by rw [evalF_var_any, hWB3]))
                (by rw [evalF_var_any, hk3]))
              hpow))
  rw [evalF_add_nat gDefs 63 c1 _ _
      (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
        + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
             (l3Inner w3 e W3b tv md tb u v).cliff)
        + (W3a - 2) * 5 * (e + 1 + 1) + (e + 1)) 1
      (evalF_add_nat gDefs 63 c1 _ _
        (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
          + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
               (l3Inner w3 e W3b tv md tb u v).cliff)
          + (W3a - 2) * 5 * (e + 1 + 1)) (e + 1)
        (evalF_add_nat gDefs 63 c1 _ _
          (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
            + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
                 (l3Inner w3 e W3b tv md tb u v).cliff))
          ((W3a - 2) * 5 * (e + 1 + 1))
          (evalF_add_nat gDefs 63 c1 _ _
            (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff)
            (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
               (l3Inner w3 e W3b tv md tb u v).cliff)
            (evalF_add_nat gDefs 63 c1 _ _ (4 * w3)
              ((lookupPPCost (2 * w3) (e + 2) tv tb).cliff)
              (evalF_mul_nat gDefs 63 c1 _ _ 4 w3 (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw1]))
              (cliffLk_app_value 59 c1 _ _ _ (2 * w3) (e + 2) tv tb harr1
                (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hw1]))
                (evalF_add_nat gDefs 62 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
                  (evalF_lit_any _ _ _ _))
                (by rw [evalF_var_any, ht1])))
            hsum)
          (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 5) (e + 1 + 1)
            (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) 5
              (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
                (evalF_lit_any _ _ _ _))
              (evalF_lit_any _ _ _ _))
            (evalF_add_nat gDefs 63 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
              (evalF_lit_any _ _ _ _))))
        (by rw [evalF_var_any, hell1]))
      (evalF_lit_any _ _ _ _)]
  rw [l3Total_cliff]

/-! ### §23g ★★★★★★ **THE SEVENTEENTH COLUMN, WELDED** -/

theorem gLoop3_resource_is_the_parse :
    gL3Req.resource =
      [ (ResKey.toffoli, .app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.clifford,
          .app "cliffL3"
            [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "tOff"]) ] := rfl

/-- ★ FIVE keys, all five `specCostOK`-constrained.  ⚠ `2 ≤ W3a` is the block's own `requires` and
    is spent EXACTLY where the ℕ-monus `WA − 2` appears — three times, once per line that mentions
    it.  Nothing else is assumed on this side. -/
theorem gLoop3_R_count_parsed (dim w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) (hWa : 2 ≤ W3a) :
    specCostOK gL3Req gDefs 64 (gCtxL3 dim w3 W3a W3b (e + 1) md tv tb)
      (l3Total w3 W3a W3b e tv md tb) := by
  intro key val hmem
  rw [gLoop3_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l3Total w3 W3a W3b e tv md tb).toff)
      (toffL3_evalF dim w3 W3a W3b e md tv tb hWa)
  · refine toI_of_natCast_eq (m := (l3Total w3 W3a W3b e tv md tb).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffL3_evalF dim w3 W3a W3b e md tv tb hWa)]
    exact congrArg _ (l3Total_t w3 W3a W3b e tv md tb).symm
  · refine toI_of_natCast_eq (m := (l3Total w3 W3a W3b e tv md tb).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (l3Total_rot w3 W3a W3b e tv md tb).symm
  · exact toI_of_natCast_eq (m := (l3Total w3 W3a W3b e tv md tb).meas)
      (measL3_evalF dim w3 W3a W3b e md tv tb hWa)
  · exact toI_of_natCast_eq (m := (l3Total w3 W3a W3b e tv md tb).cliff)
      (cliffL3_evalF dim w3 W3a W3b e md tv tb hWa)

/-- ★★★★★★ **`gLoop3`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, at a REAL
    table on both channels, over a NESTED loop.  ⚠ `1 ≤ w3` is spent on the CIRCUIT half only
    (`lookupPP`'s `1 ≤ a`) and `2 ≤ W3a` on the SPEC half only (three `WA − 2` monuses). -/
theorem gLoop3_R_count_parsed_holds (dim w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv rcv cbv : Nat)
    (tb : Nat → Nat) (env : VarEnv) (off : Nat) (mm : MapExpr) (hm : mm.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hw : 1 ≤ w3v) (hWa : 2 ≤ W3av) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 40) env
        (Circ.call "gLoop3"
          [.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit rcv, .lit cbv] mm))
      gL3Req gDefs 64 (gCtxL3 dim w3v W3av W3bv (e + 1) mdv tv tb) :=
  Meaning.SpecCost.intro
    (gLoop3_elab_cost env env off mm hm w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv rcv cbv tb
      haenv hw)
    (gLoop3_R_count_parsed dim w3v W3av W3bv e tv mdv tb hWa)

/-- ⚠ ANTI-VACUITY, **INSIDE `gLoop3`'s OWN `requires`**, every conjunct checked numerically at
    `w3 = 2, W3a = 3, W3b = 8, ell = 16, modulus = 35597 = pAt(0), dlogBase = 0, resBase = 12,
    helpBase = 66, addrBase = 120, ppBase = 124, tOff = 0, recBase = 1024, cb = 0`, with
    `i = 0`, `D = 2`, `offL3c = 0`, `primeStride` ANY, `recTop = 2048`, `dim = 4096`:
      `2 ≤ W3a`                        → `2 ≤ 3`                    ✓
      `2 ≤ ell`                        → `2 ≤ 16`                   ✓
      `0 < w3`                         → `0 < 2`                    ✓
      `ell ≤ W3b·w3`                   → `16 ≤ 16`                  ✓
      `0 < W3b`                        → `0 < 8`                    ✓
      `modulus = pAt(i)`               → `35597 = pAt(0)`           ✓
      `pAt(i) ≤ 2^ell`                 → `35597 ≤ 65536`            ✓
      `tOff = i·primeStride + offL3c`  → `0 = 0·s + 0`              ✓ (at `i = 0`, ANY stride)
      `dlogBase + 3(D+2) ≤ resBase`    → `0 + 12 = 12 ≤ 12`         ✓
      `resBase + 3(ell+2) ≤ helpBase`  → `12 + 54 = 66 ≤ 66`        ✓
      `helpBase + 3(ell+2) ≤ addrBase` → `66 + 54 = 120 ≤ 120`      ✓
      `addrBase + 2·w3 ≤ ppBase`       → `120 + 4 = 124 ≤ 124`      ✓
      `ppBase + 2^(2w3) ≤ dim`         → `124 + 16 = 140 ≤ 4096`    ✓
      `cb + 2^(2w3) − 2w3 − 1 + (W3a−2)(W3b(2^(2w3) − 2w3 + 3ell) + ell + 1) + ell + 1 ≤ recTop`
                                       → `11 + 1·(8·60 + 17) + 17 = 525 ≤ 2048` ✓
      `recBase + (W3a−2)·W3b ≤ recTop` → `1024 + 8 = 1032 ≤ 2048`   ✓
      `recTop ≤ dim`                   → `2048 ≤ 4096`              ✓
    ⚠ `ell ≥ 16` IS FORCED, not chosen: `pAt(0) = 35597` and `pAt(i) ≤ 2^ell`.  A witness at a
    convenient `ell = 2` would be OUTSIDE the block's own `requires` — the exact trap §14 records
    `gLoop2Step` falling into. -/
theorem gLoop3_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 40) []
        (Circ.call "gLoop3"
          [.lit 2, .lit 3, .lit 8, .lit 16, .lit 35597, .lit 0, .lit 12, .lit 120, .lit 124,
           .lit 66, .lit 0, .lit 1024, .lit 0] MapExpr.idM))
      gL3Req gDefs 64 (gCtxL3 4096 2 3 8 16 35597 0 (fun i => i)) :=
  gLoop3_R_count_parsed_holds 4096 2 3 8 15 35597 0 12 120 124 66 0 1024 0 (fun i => i) [] 0
    MapExpr.idM rfl rfl (by norm_num) (by norm_num)

/-- ★★ …AND THE LEDGER REPRODUCES THE PRE-FLIGHT'S NUMBERS EXACTLY.  At `w3 = 2, W3a = 3, W3b = 8,
    ell = 16` the harness measured `toffoli 355`, `t 2485`, `meas 533` on the ELABORATED call, by a
    completely independent ℚ-shadow implementation.  These three keys are TABLE-BLIND (only
    `clifford` reads `Tanf`), so they can be asserted here without a table and they are a genuine
    two-implementation agreement, not a restatement. -/
theorem gLoop3_witness_cost_is_nonzero :
    (l3Total 2 3 8 15 0 35597 (fun i => i)).toff = 355
  ∧ (l3Total 2 3 8 15 0 35597 (fun i => i)).t = 2485
  ∧ (l3Total 2 3 8 15 0 35597 (fun i => i)).meas = 533 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [l3Total_toff]; decide
  · rw [l3Total_t, l3Total_toff]; decide
  · rw [l3Total_meas]; decide

theorem gLoop3_unelaborated_call_refuses_to_price (env : VarEnv) (tb : Nat → Nat) :
    Circ.cost? env [("Tanf", tb)]
      (Circ.call "gLoop3"
        [.lit 2, .lit 3, .lit 8, .lit 16, .lit 35597, .lit 0, .lit 12, .lit 120, .lit 124,
         .lit 66, .lit 0, .lit 1024, .lit 0] MapExpr.idM) = none :=
  rfl

/-! ## §25 ★★★★★★ THE VENT LEDGER — `maskedPhaseFlips`, AND THE BAND OF CUBES IT IS CALLED IN

★ **THE PRE-FLIGHT WAS RUN FIRST** (`scripts/ProbeSpecPreflight.lean`, owner's standing
instruction), on the three columns this section serves:

  `gLoop4Step`   `--pin W4=2,ell=2,j=0,f=2,trunc=2000000,P=1`  → **AGREES** at `w4 = 2,3,4,5`
  `gLoop4`       `--pin W4=2,ell=2,f=21,trunc=2000000,P=1`     → **AGREES** at `w4 = 2,3,4,5`
  `gUnloop3Step` `--pin j=2,k=0,W3a=3,W3b=1,ell=2,modulus=3`   → **AGREES** at `w3 = 2,3,4,5`

all five keys compared separately, **0 DIVERGES**, every point GROUND and fuel-stable.

★ ONE FAMILY, THREE COLUMNS.  §22's header names `toffVent`/`czVent`/`cliffVent` as the one ledger
family this file did not carry, and it is exactly what separates `gLoop3Step` (vent-free) from its
two twins.  It is built ONCE here, at arbitrary widths and an arbitrary table.

⚠⚠ **A CZ IS THREE CLIFFORDS, AND THE ARTIFACT'S `czVent` COUNTS CZ GATES, NOT CLIFFORDS.**
`maskedPhaseFlips` emits `Circ.ctrl _ (Circ.Rz _ 0)`; MEASURED on the elaborate, one such gate
prices to `{ cliff := 3 }` (`scripts/ProbeG25Cz.lean`).  `cliffVent`/`cliffL4Step`/`cliffU3Step`
all carry the `3 *` in the artifact, and `czVentN` below is the BARE gate count so that the two
sides multiply by three in the same place. -/

/-- ★ the CZ layer of ONE cube: `Σ_{mL < 2^kL} popCountBelow(2^kH, Tbar[tOff + mL])`, the inner
    double sum of the artifact's `czVent`. -/
def czTableN (kL kH tOff : Nat) (tb : Nat → Nat) : Nat :=
  ∑ mL ∈ Finset.range (2 ^ kL), popCount (tb (tOff + mL)) (2 ^ kH)

/-- ★ the vent of a whole released outcome word: one cube per bit `b`, at stride `2^kL`.  This is
    `czVent(n, W, tOff)` with `kL = n/2`, `kH = n − n/2`. -/
def czVentN (kL kH W tOff : Nat) (tb : Nat → Nat) : Nat :=
  ∑ b ∈ Finset.range W, czTableN kL kH (tOff + b * 2 ^ kL) tb

/-- `cliffPPTotal(k)` — the power-product bracket, opened AND released. -/
def cliffPPTotalN (k : Nat) : Nat := 5 * (2 ^ k - k - 1) + 2 * k + 2

/-- `toffVent(n)` — the two half-brackets' Toffolis (and, identically, their measurements). -/
def toffVentN (n : Nat) : Nat := (2 ^ (n / 2) - n / 2 - 1) + (2 ^ (n - n / 2) - (n - n / 2) - 1)

/-- ★ the CZ analogue of §12b's `gSum_testBit_eq_popCount`: the `3` rides OUT of the sum. -/
theorem gSum_testBit_eq_three_popCount (s m : Nat) :
    (∑ k ∈ Finset.range m, (if s.testBit k then 3 else 0)) = 3 * popCount s m := by
  rw [← gSum_testBit_eq_popCount s m, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by split <;> simp)

/-- three Cliffords where the mask bit is set, nothing where it is not. -/
def gCzCell (p : Nat) (k : Nat) : Cost := if p.testBit k then { cliff := 3 } else {}

theorem gMaskedPhaseFlips_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "maskedPhaseFlips" = some d
      ∧ d.params = ["kL", "kH", "ppLow", "ppHigh", "tOff"]
      ∧ d.body =
          Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.var "kL"))
            (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.var "kH"))
              (Circ.ite
                (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (.var "tOff") (.var "mL")))
                  (.var "mH"))
                (Circ.ctrl (GExpr.add (.var "ppLow") (.var "mL"))
                  (Circ.Rz (GExpr.add (.var "ppHigh") (.var "mH")) (.lit 0)))
                Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ `Circ.cif` is TRANSPARENT to the cost walk, as a theorem on the elaborate — the classical
    guard never reaches the tally.  §17a's `cif_fan_cost` uses this fact through `rfl` on a leaf
    body; a CALL body needs it as a lemma. -/
theorem cost_cif_body {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (e : GExpr) (b : Circ)
    (c : Cost) (h : (elabAt gGadgets aenv f env b).costN? 0 lenv aenv = some c) :
    (elabAt gGadgets aenv (f + 1) env (Circ.cif e b)).costN? 0 lenv aenv = some c := by
  rw [FormalRV.QParam.elab_cif]; exact h

/-! ★★ **ONE CUBE OF THE VENT, AT ARBITRARY WIDTHS AND AN ARBITRARY `Tbar`.**  Same shape as §20e's
`gLookupPP_table_cost` — a `for`-over-`for`-over-`if` — and the same two bridges close it, with `3`
in place of `1` because the leaf is a CZ.  ⚠ THE CELL NEEDS `f + 3`, NOT `f + 1`: the leaf is
`ctrl (Rz _ 0)`, TWO constructors below the `ite`, and `elabAt` at a bare variable fuel does not
reduce.  §20e's cell is one `CX` and got away with `cases f`. -/
set_option maxHeartbeats 1000000 in
theorem gMaskedPhaseFlips_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kLE kHE plE phE tE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (kLv kHv tv : Nat) (tb : Nat → Nat)
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (hkL : kLE.eval eenv aenv = kLv) (hkH : kHE.eval eenv aenv = kHv)
    (htE : tE.eval eenv aenv = tv) :
    (elabAt gGadgets aenv (f + 6) eenv
        (Circ.call "maskedPhaseFlips" [kLE, kHE, plE, phE, tE] m)).costN? 0 lenv aenv
      = some { cliff := 3 * czTableN kLv kHv tv tb } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMaskedPhaseFlips_defines
  have hsub : d.body.substE (d.params.zip
      ([kLE, kHE, plE, phE, tE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.lit (kLE.eval eenv aenv)))
          (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.lit (kHE.eval eenv aenv)))
            (Circ.ite
              (GPred.testBit (GExpr.idx "Tbar"
                  (GExpr.add (.lit (tE.eval eenv aenv)) (.var "mL"))) (.var "mH"))
              (Circ.ctrl (GExpr.add (.lit (plE.eval eenv aenv)) (.var "mL"))
                (Circ.Rz (GExpr.add (.lit (phE.eval eenv aenv)) (.var "mH")) (.lit 0)))
              Circ.skip)) := by
    rw [hparams, hbody]; rfl
  rw [show f + 6 = (f + 5) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 5) eenv hfind
        [kLE, kHE, plE, phE, tE] hm, hsub, hkL, hkH, htE]
  refine Eq.trans (cost_forRange_body_sum lenv (f + 4) eenv "mL" (.lit 0)
    (GExpr.pow (.lit 2) (.lit kLv)) _
    (fun s => ({ cliff := 3 * popCount (tb (tv + s)) (2 ^ kHv) } : Cost)) (2 ^ kLv)
    (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]) ?_) ?_
  · intro s _
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 3)
      (("mL", (GExpr.lit 0).eval eenv aenv + s) :: eenv) "mH" (.lit 0)
      (GExpr.pow (.lit 2) (.lit kHv)) _
      (gCzCell (tb (tv + s))) (2 ^ kHv) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]) ?_) ?_
    · intro j _
      by_cases hb : (tb (tv + s)).testBit j
      · have hq : (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (.lit tv) (.var "mL")))
            (GExpr.var "mH")).eval
              (("mH", (GExpr.lit 0).eval
                  (("mL", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv + j)
                :: ("mL", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = true := by
          simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hbar, hb]
        rw [show f + 3 = (f + 2) + 1 from rfl,
            FormalRV.QParam.elab_ite_true gGadgets aenv (f + 2) _ hq, gCzCell, if_pos hb]
        rfl
      · have hq : (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (.lit tv) (.var "mL")))
            (GExpr.var "mH")).eval
              (("mH", (GExpr.lit 0).eval
                  (("mL", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv + j)
                :: ("mL", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = false := by
          simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hbar, hb]
        rw [show f + 3 = (f + 2) + 1 from rfl,
            FormalRV.QParam.elab_ite_false gGadgets aenv (f + 2) _ hq, gCzCell, if_neg hb]
        rfl
    · congr 1
      simp only [gCzCell, Cost.mk.injEq, apply_ite Cost.t, apply_ite Cost.toff,
        apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
      refine ⟨by simp, by simp, ?_, by simp, by simp⟩
      simpa using gSum_testBit_eq_three_popCount (tb (tv + s)) (2 ^ kHv)
  · congr 1
    simp only [Cost.mk.injEq]
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    rw [czTableN, Finset.mul_sum]

/-! ★★★ **THE WHOLE VENT BAND — one cube per released bit, at stride `2^kL`.**
⚠ STATED AT ARBITRARY ARGUMENT EXPRESSIONS AND WITH THE INDEX DEPENDENCE AS A HYPOTHESIS, so that
the two call sites in `gLoop4Step` (cubes `tOff` and `tOff + 2^w4`) and the two in `gUnloop3Step`
spend the SAME lemma. -/
theorem gVent_band_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE condE kLE kHE plE phE tE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (Wv kLv kHv tv : Nat) (tb : Nat → Nat)
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (hWE : WE.eval eenv aenv = Wv)
    (hkL : ∀ k : Nat, kLE.eval (("b", (0 : Nat) + k) :: eenv) aenv = kLv)
    (hkH : ∀ k : Nat, kHE.eval (("b", (0 : Nat) + k) :: eenv) aenv = kHv)
    (htE : ∀ k : Nat, tE.eval (("b", (0 : Nat) + k) :: eenv) aenv = tv + k * 2 ^ kLv) :
    (elabAt gGadgets aenv (f + 8) eenv
        (Circ.forRange "b" (.lit 0) WE
          (Circ.cif condE
            (Circ.call "maskedPhaseFlips" [kLE, kHE, plE, phE, tE] m)))).costN? 0 lenv aenv
      = some { cliff := 3 * czVentN kLv kHv Wv tv tb } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 7) eenv "b" (.lit 0) WE _
    (fun b => ({ cliff := 3 * czTableN kLv kHv (tv + b * 2 ^ kLv) tb } : Cost)) Wv
    (by simpa using hWE) ?_) ?_
  · intro k _
    exact cost_cif_body lenv _ (f + 6) _ _ _
      (gMaskedPhaseFlips_elab_cost (aenv := aenv) _ lenv f kLE kHE plE phE tE m hm
        kLv kHv (tv + k * 2 ^ kLv) tb hbar (hkL k) (hkH k) (htE k))
  · congr 1
    simp only [Cost.mk.injEq]
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    rw [czVentN, Finset.mul_sum]

/-- ⚠ ANTI-VACUITY FOR THE VENT ITSELF — a vent that priced to ZERO would satisfy every column
    below and test nothing.  At `Tbar = id`: `kL = kH = 2` gives `Σ_{mL<4} popCount(mL, 4)
    = 0+1+1+2 = 4` CZ, and the band of `W = 3` cubes at stride `4` reads rows `0..11`. -/
theorem gVent_is_not_zero :
    czTableN 2 2 0 (fun i => i) = 4
  ∧ czVentN 2 2 3 0 (fun i => i) = 4 + 6 + 10
  ∧ czVentN 2 2 3 0 (fun _ => 0) = 0 :=
  ⟨by decide, by decide, by decide⟩

/-! ### §25b THE TWO INLINED BLOCKS OF `gLoop4Step`, EACH AS ITS OWN THEOREM

⚠⚠ **A `_` FOR AN INLINED BODY DOES NOT ELABORATE.**  `cost_embed`/`cost_cif_body` determine their
body `b` by unifying their CONCLUSION with the goal, so an argument that is itself a `cost_seq`
chain leaves `elabAt f env ?b =?= ?A ⨾ ?B` unsolvable.  MEASURED: written inline, both blocks below
fail with an application type mismatch naming exactly that metavariable.  Stated as theorems with
the constructors spelled out, they elaborate — and the first of them says, as a theorem rather than
as a remark, that the artifact's INLINED `gidneyModAddBack` costs what the CALL costs. -/

/-- ★★ **THE INLINED `gidneyModAddBack` COSTS EXACTLY `backCost`.**  `CX ⨾ conditionalAddPNC(j+2)
    ⨾ H ⨾ measure ⨾ when: X` — the callee's body verbatim, with its measurement at the caller's
    own next free slot.  `Circ.costN?` prices by CONSTRUCTOR and never by slot, so the vector is
    `gidneyModAddBack`'s unchanged.

    ⚠⚠ **I DELETED THIS ON 2026-09-01 AS "DEAD" AND THAT WAS WRONG — RESTORED THE SAME DAY.**
    `gLoop4Step`'s chain no longer uses it (the artifact flattened that block, so the five
    statements are spine links and the chain carries five cells inline).  But `Tail.lean`'s
    `gUnloop3Step` still does, and my grep for callers was truncated by a `head`.  A lemma with one
    remaining caller is not duplication. -/
theorem backInline_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (src tgt aW aflag ap acb slot : GExpr) (j pv : Nat)
    (hWE : aW.eval eenv aenv = j + 2) (hpE : ap.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 25) eenv
        (Circ.seq (Circ.CX src tgt)
          (Circ.seq (Circ.call "conditionalAddPNC" [aW, aflag, ap, acb] MapExpr.idM)
            (Circ.seq (Circ.H tgt)
              (Circ.seq (Circ.measure tgt slot)
                (Circ.cif slot (Circ.X tgt))))))).costN? 0 lenv aenv
      = some (backCost (j + 1) pv) := by
  rw [show f + 25 = f + 21 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gConditionalAddPNC_elab_cost eenv lenv (f + 3) aW aflag ap acb MapExpr.idM rfl j pv
        hWE hpE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
          (show (elabAt gGadgets aenv (f + 21) eenv
              (Circ.cif slot (Circ.X tgt))).costN? 0 lenv aenv
            = some ({ cliff := 1 } : Cost) from rfl))))) ?_
  simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, backCost, condAddCost,
    Cost.mk.injEq, show j + 1 + 1 = j + 2 from rfl]
  and_intros <;> first | omega | trivial

/-- ★ the `when c[wrapflag]:` block — a second `lookupPP` at the OTHER cube, `gidneyCompare` under
    an `@ shift`, and the `mxDescending` that releases it.  ⚠ The guard is charged NOTHING and the
    body is charged IN FULL: `Circ.costN?` prices a `cif` by its body, which is what makes the
    `resource` line a WORST-CASE bound and not an expectation. -/
-- ⚠⚠⚠ **FUEL RESTATED AS A BOUNDED VARIABLE, 2026-09-01 — THIS IS WHAT REMOVES THE FLOOR.**
--
-- It used to read `(f : Nat) … (elabAt … (f + 24) …)`.  That form can only be applied at a fuel
-- LITERALLY of the shape `f + 24`, so a caller whose spine hands this cell `f + 20` would have to
-- pass `f - 4` — which ℕ truncates, so it cannot.  That single obstruction is what forced
-- `gLoop4Step_elab_cost` to RAISE its own fuel by four, and the raise is what made the concrete
-- instantiations downstream explode (200 k → 1 M → 4 M heartbeats, still climbing).
--
-- ★ `(F : Nat) (hF : 24 ≤ F)` says the same thing without the arithmetic straitjacket: the lemma
--   holds at EVERY sufficient fuel, and `omega` discharges the bound at each use.  The proof is
--   unchanged — one `obtain` recovers the old shape.
theorem cmpBlock_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (F : Nat) (hF : 24 ≤ F)
    (lkA lkW lkAb lkPb lkPos lkPs lkT lkCb obase cmpN cmpCb mxW mxB mxS mxCb : GExpr)
    (av Wv tv j : Nat) (tanf : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (haE : lkA.eval eenv aenv = av) (hWE : lkW.eval eenv aenv = Wv)
    (htE : lkT.eval eenv aenv = tv) (ha : 1 ≤ av)
    (hcN : cmpN.eval eenv aenv = j + 2) (hmx : mxW.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv F eenv
        (Circ.seq
          (Circ.call "lookupPP" [lkA, lkW, lkAb, lkPb, lkPos, lkPs, lkT, lkCb] MapExpr.idM)
          (Circ.seq (Circ.embed obase (Circ.call "gidneyCompare" [cmpN, cmpCb] MapExpr.idM))
            (Circ.call "mxDescending" [mxW, mxB, mxS, mxCb] MapExpr.idM)))).costN? 0 lenv aenv
      = some (lookupPPCost av Wv tv tanf + (compareCost (j + 2) + mxDescCost (j + 2))) := by
  -- recover the old literal shape from the bound; the rest of the proof is untouched
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 24 := ⟨F - 24, by omega⟩
  rw [show f + 24 = f + 22 + 1 + 1 from by omega]
  exact FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gLookupPP_elab_cost eenv lenv (f + 7) lkA lkW lkAb lkPb lkPos lkPs lkT lkCb MapExpr.idM rfl
      av Wv tv tanf hanf haE hWE htE ha)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cost_embed eenv lenv (f + 21) obase _ _
        (gidneyCompare_elab_cost eenv lenv f cmpN cmpCb MapExpr.idM rfl j hcN))
      (mxDescending_elab_cost eenv lenv (f + 15) mxW mxB mxS mxCb MapExpr.idM rfl (j + 2) hmx))

/-! ### §25c `gLoop4Step` — THE EIGHTEENTH COLUMN, AND THE FIRST WITH A VENT

★ THIRTEEN STATEMENTS, EVERY ONE OF THEM ALREADY PRICED: `cxCascade` ×2 (§6b), `lookupPP` ×2
(§20), `gidneyModAddSub` (§22a), `mxDescending` ×2 (§6b), the INLINED `gidneyModAddBack` (§25b),
the `when` block (§25b), `powerProduct` ×2 and `powerProductRelease` ×2 (§20), and the two vent
bands of §25a.

⚠ THE FUEL FLOOR IS COMPUTED FROM THE PARSE, NOT RAISED UNTIL IT STOPPED MOVING.  The body is a
13-statement `⨾` spine, so statement `i` (0-based) elaborates at `F₀ − 1 − i` and the last at
`F₀ − 12`.  The deepest demand is the `when` block at `i = 5`: `1` for the `cif`, then §25b's `24`
⇒ `F₀ − 6 ≥ 25`, i.e. `F₀ ≥ 31`; the call itself is one more.  Hence `f + 32`.
★ A CALL PEEL IS A LEVEL OF ITS OWN ON TOP OF THE `.seq`. -/

-- ⚠⚠⚠ **RE-SIGNED 2026-09-01 — THE ARTIFACT'S SYNTAX MOVED AND THIS PIN DID NOT.**
--
-- `70_Gidney2025.prog` used to write five of these statements as a BLOCK:
--     @ shift(accBase):
--       CX(3*f+1, 3*(f+1)+2)
--       conditionalAddPNC(...) @ id()
--       ...
-- which parses as ONE `Circ.embed` wrapped around a five-statement `seq`.  It now writes them at
-- top level with ABSOLUTE wire indices, and only `conditionalAddPNC` carries `@ shift(accBase)`.
--
-- ★★ THE CIRCUIT AND THE COST ARE UNCHANGED — this is a re-bracketing, which is why `l4StepCost`
--    and the `.prog`'s own `cliffL4Step` are untouched.  What changed is the TERM: those five
--    statements are no longer a subterm, they are five links of the top-level spine.
-- ⚠ The break was LATENT: a `.prog` edit does not invalidate the olean that parses it, so this
--   stayed green as a REPLAY until a rebuild was forced.
-- ⚠ Transcribed from the compiler's own printout of the parse, not hand-written.  Note the
--   parentheses: `⨾` is `infixr:25`, BELOW `=` at 50, so without them it swallows the equation.
theorem gLoop4Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop4Step" = some d
      ∧ d.params = ["w4", "f", "trunc", "resBase", "accBase", "addrBase", "ppBase", "j",
                    "tOff", "cb"]
      ∧ d.body =
          (          Circ.call "cxCascade"
              [GExpr.var "w4", GExpr.lit 3,
                ((GExpr.var "resBase").add ((GExpr.lit 3).mul ((GExpr.var "j").mul (GExpr.var "w4")))).add
                  (GExpr.lit 1),
                GExpr.lit 1, GExpr.var "addrBase"]
              (MapExpr.gen (GExpr.var "#i")) ⨾
            Circ.call "lookupPP"
                [GExpr.var "w4", (GExpr.var "f").add (GExpr.lit 1), GExpr.var "addrBase", GExpr.var "ppBase",
                  GExpr.var "accBase", GExpr.lit 3, GExpr.var "tOff", GExpr.var "cb"]
                (MapExpr.gen (GExpr.var "#i")) ⨾
              Circ.embed (GExpr.var "accBase")
                  (Circ.call "gidneyModAddSub"
                    [GExpr.var "f",
                      (((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).sub
                        (GExpr.lit 1)]
                    (MapExpr.gen (GExpr.var "#i"))) ⨾
                Circ.call "mxDescending"
                    [(GExpr.var "f").add (GExpr.lit 1), GExpr.var "accBase", GExpr.lit 3,
                      ((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).sub
                            (GExpr.lit 1)).add
                        (GExpr.var "f")]
                    (MapExpr.gen (GExpr.var "#i")) ⨾
                  Circ.CX (((GExpr.var "accBase").add ((GExpr.lit 3).mul (GExpr.var "f"))).add (GExpr.lit 1))
                      (((GExpr.var "accBase").add ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                        (GExpr.lit 2)) ⨾
                    Circ.embed (GExpr.var "accBase")
                        (Circ.call "conditionalAddPNC"
                          [(GExpr.var "f").add (GExpr.lit 1),
                            ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1))).add (GExpr.lit 2),
                            GExpr.var "trunc",
                            (((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).add
                              ((GExpr.lit 2).mul (GExpr.var "f"))]
                          (MapExpr.gen (GExpr.var "#i"))) ⨾
                      Circ.H
                          (((GExpr.var "accBase").add ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                            (GExpr.lit 2)) ⨾
                        Circ.measure
                            (((GExpr.var "accBase").add ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                              (GExpr.lit 2))
                            (((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).add
                                  ((GExpr.lit 2).mul (GExpr.var "f"))).add
                              (GExpr.var "f")) ⨾
                          Circ.cif
                              (((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).add
                                    ((GExpr.lit 2).mul (GExpr.var "f"))).add
                                (GExpr.var "f"))
                              (Circ.X
                                (((GExpr.var "accBase").add ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                                  (GExpr.lit 2))) ⨾
                            Circ.cif
                                (((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).add
                                      ((GExpr.lit 2).mul (GExpr.var "f"))).add
                                  (GExpr.var "f"))
                                (Circ.call "lookupPP"
                                    [GExpr.var "w4", (GExpr.var "f").add (GExpr.lit 1), GExpr.var "addrBase",
                                      GExpr.var "ppBase", GExpr.var "accBase", GExpr.lit 3,
                                      (GExpr.var "tOff").add ((GExpr.lit 2).pow (GExpr.var "w4")),
                                      ((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub
                                                (GExpr.var "w4")).add
                                            ((GExpr.lit 3).mul (GExpr.var "f"))).add
                                        (GExpr.lit 1)]
                                    (MapExpr.gen (GExpr.var "#i")) ⨾
                                  Circ.embed (GExpr.var "accBase")
                                      (Circ.call "gidneyCompare"
                                        [(GExpr.var "f").add (GExpr.lit 1),
                                          ((GExpr.var "cb").add
                                                ((GExpr.lit 2).mul
                                                  (((GExpr.lit 2).pow (GExpr.var "w4")).sub (GExpr.var "w4")))).add
                                            ((GExpr.lit 3).mul (GExpr.var "f"))]
                                        (MapExpr.gen (GExpr.var "#i"))) ⨾
                                    Circ.call "mxDescending"
                                      [(GExpr.var "f").add (GExpr.lit 1), GExpr.var "accBase", GExpr.lit 3,
                                        (((GExpr.var "cb").add
                                                  ((GExpr.lit 2).mul
                                                    (((GExpr.lit 2).pow (GExpr.var "w4")).sub (GExpr.var "w4")))).add
                                              ((GExpr.lit 4).mul (GExpr.var "f"))).add
                                          (GExpr.lit 1)]
                                      (MapExpr.gen (GExpr.var "#i"))) ⨾
                              Circ.call "powerProduct"
                                  [(GExpr.var "w4").div (GExpr.lit 2), GExpr.var "addrBase", GExpr.var "ppBase"]
                                  (MapExpr.gen (GExpr.var "#i")) ⨾
                                Circ.call "powerProduct"
                                    [(GExpr.var "w4").sub ((GExpr.var "w4").div (GExpr.lit 2)),
                                      (GExpr.var "addrBase").add ((GExpr.var "w4").div (GExpr.lit 2)),
                                      (GExpr.var "ppBase").add ((GExpr.lit 2).pow ((GExpr.var "w4").div (GExpr.lit 2)))]
                                    (MapExpr.gen (GExpr.var "#i")) ⨾
                                  Circ.forRange "b" (GExpr.lit 0) ((GExpr.var "f").add (GExpr.lit 1))
                                      (Circ.cif
                                        ((((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub
                                                      (GExpr.var "w4")).sub
                                                  (GExpr.lit 1)).add
                                              (GExpr.var "f")).add
                                          (GExpr.var "b"))
                                        (Circ.call "maskedPhaseFlips"
                                          [(GExpr.var "w4").div (GExpr.lit 2),
                                            (GExpr.var "w4").sub ((GExpr.var "w4").div (GExpr.lit 2)),
                                            GExpr.var "ppBase",
                                            (GExpr.var "ppBase").add
                                              ((GExpr.lit 2).pow ((GExpr.var "w4").div (GExpr.lit 2))),
                                            ((GExpr.var "tOff").mul (GExpr.lit 4096)).add
                                              ((GExpr.var "b").mul
                                                ((GExpr.lit 2).pow ((GExpr.var "w4").div (GExpr.lit 2))))]
                                          (MapExpr.gen (GExpr.var "#i")))) ⨾
                                    Circ.forRange "b" (GExpr.lit 0) ((GExpr.var "f").add (GExpr.lit 1))
                                        (Circ.cif
                                          (((((GExpr.var "cb").add
                                                        ((GExpr.lit 2).mul
                                                          (((GExpr.lit 2).pow (GExpr.var "w4")).sub
                                                            (GExpr.var "w4")))).add
                                                    ((GExpr.lit 4).mul (GExpr.var "f"))).add
                                                (GExpr.lit 1)).add
                                            (GExpr.var "b"))
                                          (Circ.call "maskedPhaseFlips"
                                            [(GExpr.var "w4").div (GExpr.lit 2),
                                              (GExpr.var "w4").sub ((GExpr.var "w4").div (GExpr.lit 2)),
                                              GExpr.var "ppBase",
                                              (GExpr.var "ppBase").add
                                                ((GExpr.lit 2).pow ((GExpr.var "w4").div (GExpr.lit 2))),
                                              (((GExpr.var "tOff").add ((GExpr.lit 2).pow (GExpr.var "w4"))).mul
                                                    (GExpr.lit 4096)).add
                                                ((GExpr.var "b").mul
                                                  ((GExpr.lit 2).pow ((GExpr.var "w4").div (GExpr.lit 2))))]
                                            (MapExpr.gen (GExpr.var "#i")))) ⨾
                                      Circ.call "powerProductRelease"
                                          [(GExpr.var "w4").div (GExpr.lit 2), GExpr.var "addrBase", GExpr.var "ppBase",
                                            (((GExpr.var "cb").add
                                                      ((GExpr.lit 2).mul
                                                        (((GExpr.lit 2).pow (GExpr.var "w4")).sub
                                                          (GExpr.var "w4")))).add
                                                  ((GExpr.lit 5).mul (GExpr.var "f"))).add
                                              (GExpr.lit 2)]
                                          (MapExpr.gen (GExpr.var "#i")) ⨾
                                        Circ.call "powerProductRelease"
                                            [(GExpr.var "w4").sub ((GExpr.var "w4").div (GExpr.lit 2)),
                                              (GExpr.var "addrBase").add ((GExpr.var "w4").div (GExpr.lit 2)),
                                              (GExpr.var "ppBase").add
                                                ((GExpr.lit 2).pow ((GExpr.var "w4").div (GExpr.lit 2))),
                                              ((((((GExpr.var "cb").add
                                                                    ((GExpr.lit 2).mul
                                                                      (((GExpr.lit 2).pow (GExpr.var "w4")).sub
                                                                        (GExpr.var "w4")))).add
                                                                ((GExpr.lit 5).mul (GExpr.var "f"))).add
                                                            (GExpr.lit 2)).add
                                                        ((GExpr.lit 2).pow ((GExpr.var "w4").div (GExpr.lit 2)))).sub
                                                    ((GExpr.var "w4").div (GExpr.lit 2))).sub
                                                (GExpr.lit 1)]
                                            (MapExpr.gen (GExpr.var "#i")) ⨾
                                          Circ.call "cxCascade"
                                            [GExpr.var "w4", GExpr.lit 3,
                                              ((GExpr.var "resBase").add
                                                    ((GExpr.lit 3).mul ((GExpr.var "j").mul (GExpr.var "w4")))).add
                                                (GExpr.lit 1),
                                              GExpr.lit 1, GExpr.var "addrBase"]
                                            (MapExpr.gen (GExpr.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ the step's vector, written at `f = e + 1` so that every field is ADDITIVE — `1 ≤ f` is the
    block's own `requires`, and writing `e + 1` is what discharges `gidneyAddNoCarry`'s `n = j + 2`
    and `conditionalAddPNC`'s `W = j + 2` without a monus anywhere. -/
def l4StepCost (w4 e tv trv : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := 7 * (2 * (2 ^ w4 - w4 - 1) + 3 * (e + 1) + 1 + toffVentN w4)
  , toff  := 2 * (2 ^ w4 - w4 - 1) + 3 * (e + 1) + 1 + toffVentN w4
  , cliff := 2 * w4 + (lookupPPCost w4 (e + 2) tv tanf).cliff + (14 * e + 13) + 2 * (e + 2)
             + (2 * popCount trv (e + 2) + 14 * (e + 1) + 2)
             + (lookupPPCost w4 (e + 2) (tv + 2 ^ w4) tanf).cliff + (13 * e + 23) + 2 * (e + 2)
             + (cliffPPTotalN (w4 / 2) + cliffPPTotalN (w4 - w4 / 2)
                + 3 * czVentN (w4 / 2) (w4 - w4 / 2) (e + 2) (tv * 4096) tbar)
             + 3 * czVentN (w4 / 2) (w4 - w4 / 2) (e + 2) ((tv + 2 ^ w4) * 4096) tbar
  , meas  := 2 * (2 ^ w4 - w4 - 1) + 5 * (e + 1) + 4 + toffVentN w4 }

set_option maxHeartbeats 4000000 in
theorem gLoop4Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE fE trE rbE abE adE pbE jE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w4v e tv trv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w4v) (hfE : fE.eval eenv aenv = e + 1)
    (htrE : trE.eval eenv aenv = trv) (htE : tE.eval eenv aenv = tv)
    (hw : 2 ≤ w4v)
    -- ★★ THE FOUR EXTRA SPINE LINKS, PAID AS A SIDE CONDITION RATHER THAN AS DEPTH.
    -- The deepest cell (`cmpBlock_elab_cost`) needs fuel ≥ 24 and the lengthened spine hands it
    -- `f + 20`, so `4 ≤ f` is exactly what makes that sufficient.  ⚠ Raising the theorem's fuel to
    -- `f + 36` instead would ALSO work and is what I tried first — but it deepens elaboration for
    -- every caller, and the concrete instantiations downstream then failed to converge at four
    -- million heartbeats.  A bound costs nothing at elaboration time.
    (hf : 4 ≤ f) :
    -- ★ `cmpBlock_elab_cost` is what made this necessary: it was written `lemma eenv lenv f`, so it
    --   could be applied only at a fuel literally of shape `f + 24`, and `f - 4` is not expressible
    --   in ℕ.  It now takes a BOUNDED fuel (`F` with `24 ≤ F`), which turns "four more depth" into
    --   "four more slack" — a hypothesis instead of a deeper elaboration.
    (elabAt gGadgets aenv (f + 32) eenv
        (Circ.call "gLoop4Step" [wE, fE, trE, rbE, abE, adE, pbE, jE, tE, cbE]
          mm)).costN? 0 lenv aenv
      = some (l4StepCost w4v e tv trv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop4Step_defines
  rw [show f + 32 = f + 31 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 31) eenv hfind
        [wE, fE, trE, rbE, abE, adE, pbE, jE, tE, cbE] hm,
      hparams, hbody,
      -- ⚠ SIXTEEN ones, not twelve: seventeen spine links now.  The BASE drops four (f+19 → f+15)
      --   so the TOTAL is unchanged, and every cell below takes an offset four lower.
      show f + 31 = f + 15 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
        from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 23) _ _ _ _ _ MapExpr.idM rfl w4v ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gLookupPP_elab_cost eenv lenv (f + 9) _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w4v (e + 2) tv tanf hanf ?_ ?_ ?_ (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_embed eenv lenv (f + 23) _ _ _
      (gidneyModAddSub_elab_cost eenv lenv (f + 5) _ _ MapExpr.idM rfl e ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (mxDescending_elab_cost eenv lenv (f + 16) _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
    -- ⚠⚠ **EXPANDED 2026-09-01 — THE FIVE STATEMENTS ARE NO LONGER A SUBTERM.**
    -- They used to sit inside one `@ shift(accBase):` block, i.e. one `Circ.embed` around a
    -- five-statement `seq`, so `backInline_elab_cost` could cover them as ONE cell.  The artifact
    -- now writes them at top level, so they are five links of the SPINE and the chain must have
    -- five cells.  ★ Same circuit, same total — only the bracketing moved.
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_embed eenv lenv (f + 24) _ _ _
      (gConditionalAddPNC_elab_cost eenv lenv (f + 3) _ _ _ _ MapExpr.idM rfl e trv ?_ ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_cif_body lenv eenv (f + 20) _ _ _
      -- ★ the bounded fuel in use: the spine hands this cell `f + 20`, which the old `f + 24`
      --   form could not accept without `f - 4`.  `omega` discharges `24 ≤ f + 20 + 4`.
      (cmpBlock_elab_cost eenv lenv (f + 20) (by omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        w4v (e + 2) (tv + 2 ^ w4v) e tanf hanf ?_ ?_ ?_ (by omega) ?_ ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 13) _ _ _ MapExpr.idM rfl (w4v / 2) ?_ (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 12) _ _ _ MapExpr.idM rfl (w4v - w4v / 2) ?_
      (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gVent_band_cost eenv lenv (f + 10) _ _ _ _ _ _ _ MapExpr.idM rfl
      (e + 2) (w4v / 2) (w4v - w4v / 2) (tv * 4096) tbar hbar ?_ ?_ ?_ ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gVent_band_cost eenv lenv (f + 9) _ _ _ _ _ _ _ MapExpr.idM rfl
      (e + 2) (w4v / 2) (w4v - w4v / 2) ((tv + 2 ^ w4v) * 4096) tbar hbar ?_ ?_ ?_ ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 3) _ _ _ _ MapExpr.idM rfl (w4v / 2) ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 2) _ _ _ _ MapExpr.idM rfl
      (w4v - w4v / 2) ?_)
    (cxCascade_elab_cost eenv lenv (f + 12) _ _ _ _ _ MapExpr.idM rfl w4v ?_)
    )))))))))))))))) ?_
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hfE]
  · show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv
    simpa using htE
  · show (GExpr.lit (fE.eval eenv aenv)).eval _ aenv = e + 1
    simpa using hfE
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hfE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hfE]
  · show (GExpr.lit (trE.eval eenv aenv)).eval _ aenv = trv
    simpa using htrE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hfE]
  · show (GExpr.add (.lit (tE.eval eenv aenv))
        (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv)))).eval _ aenv = tv + 2 ^ w4v
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, htE, hwE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hfE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hfE]
  · show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE]
  · show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hfE]
  · intro k
    show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE]
  · intro k
    show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE]
  · intro k
    show (GExpr.add (GExpr.mul (.lit (tE.eval eenv aenv)) (.lit 4096))
        (GExpr.mul (.var "b")
          (GExpr.pow (.lit 2) (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))))).eval _ aenv
      = tv * 4096 + k * 2 ^ (w4v / 2)
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, beq_self_eq_true, Option.map_some,
      Option.getD_some, hwE, htE, Nat.zero_add]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hfE]
  · intro k
    show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE]
  · intro k
    show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE]
  · intro k
    show (GExpr.add
        (GExpr.mul (GExpr.add (.lit (tE.eval eenv aenv))
          (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv)))) (.lit 4096))
        (GExpr.mul (.var "b")
          (GExpr.pow (.lit 2) (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))))).eval _ aenv
      = (tv + 2 ^ w4v) * 4096 + k * 2 ^ (w4v / 2)
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, beq_self_eq_true, Option.map_some,
      Option.getD_some, hwE, htE, Nat.zero_add]
  · show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE]
  · show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE]
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · have hlk : w4v < 2 ^ w4v := pp_lt_two_pow w4v
    -- ⚠ `condAddCost` IS NEW IN THIS SET (2026-09-01).  While the five statements were covered by
    --   `backInline_elab_cost` the sum mentioned only `backCost`; the expanded chain names the
    --   conditional adder's own vector, so it has to be unfolded here too or `omega` sees an atom.
    simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, l4StepCost, cxCascadeCost,
      mxDescCost, backCost, condAddCost, compareCost, lookupPPCost, ppCost, ppRelCost,
      cliffPPTotalN, toffVentN, Cost.mk.injEq, show e + 1 + 1 = e + 2 from rfl]
    and_intros <;> first | omega | trivial

/-! ## §26 ★★★★★★ THE VENT **SPEC** LEDGER — SEVEN VALUE LEMMAS, EVERY ONE `Ctx`-GENERAL

§25 built the CIRCUIT half of `gLoop4Step`.  This section builds the other half's vocabulary: the
`define`s its `resource` block names, each as a value lemma **at an arbitrary argument `SExpr` and
an arbitrary `Ctx`**.

⚠⚠⚠ **THE GENERALITY IS THE POINT, AND THIS CAMPAIGN HAS PAID FOR LEARNING IT FOUR TIMES.**
§19b re-derived §12's and §13's `Ctx`-pinned lemmas; §20a re-derived §15's and §11's.  A lemma
stated at ONE context cannot be spent under a binder, and

    cliffL4(wW, WF, fW, tr, tOff) = Σ j < WF . cliffL4Step(wW, fW, tr, tOff + j*2*2^wW)

binds `cliffL4Step` under a `Σ` immediately — as does `cliffU3`'s DOUBLE `Σ`.  §20b's lemmas were
general the first time and GE2021's three-level `Σ m . Σ p . Σ k` then needed **zero** new value
lemmas.  Everything below takes `(F : Nat) (c : Ctx)` and arbitrary argument expressions.

★ NOTHING HERE IS A NEW RULE.  Seven lemmas, all closed by rules that predate this section:
`evalF_app_any` · `evalF_app_sum_nat` · `evalF_sum_nat` · `sum_map_range_eq_finset_sum` ·
`evalF_{add,mul,sub,pow,fdiv}_nat` · `gPopCountBelow_app_value` · `toffLk_app_value` ·
`cliffLk_app_value` · `cliffAdd_app_value` · `cliffBack_app_value`. -/

/-! ### §26a THE `define` PINS — `rfl` AGAINST `gDefs`

⚠ EVERY `SExpr` BELOW WAS READ OFF THE PARSE with `scripts/ProbeG25VentDefs.lean` (`repr` dump)
before it was written down.  A hand-transcribed nested term that merely looks right does not close
by `rfl`, and a `_lookup` that fails is the cheapest possible failure. -/

theorem gCliffCmp_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffCmp") = some ("cliffCmp", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.sub (SExpr.mul (.lit 13) (.var "n")) (.lit 3) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffVent_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffVent") = some ("toffVent", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.add
          (SExpr.app "toffLk" [SExpr.fdiv (.var "n") (.lit 2)])
          (SExpr.app "toffLk" [SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCzVent_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "czVent") = some ("czVent", d)
      ∧ d.params = ["n", "W", "tOff"]
      ∧ d.body = SExpr.sum "b" (.var "W")
          (SExpr.sum "mL" (SExpr.pow (.lit 2) (SExpr.fdiv (.var "n") (.lit 2)))
            (SExpr.app "popCountBelow"
              [ SExpr.pow (.lit 2) (SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2)))
              , SExpr.idx "Tbar"
                  (SExpr.add
                    (SExpr.add (.var "tOff")
                      (SExpr.mul (.var "b")
                        (SExpr.pow (.lit 2) (SExpr.fdiv (.var "n") (.lit 2)))))
                    (.var "mL")) ])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffVent_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffVent") = some ("cliffVent", d)
      ∧ d.params = ["n", "W", "tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.app "cliffPPTotal" [SExpr.fdiv (.var "n") (.lit 2)])
            (SExpr.app "cliffPPTotal" [SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2))]))
          (SExpr.mul (.lit 3) (SExpr.app "czVent" [.var "n", .var "W", .var "tOff"])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffL4Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL4Step") = some ("toffL4Step", d)
      ∧ d.params = ["wW", "fW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [.var "wW"]))
              (SExpr.mul (.lit 3) (.var "fW")))
            (.lit 1))
          (SExpr.app "toffVent" [.var "wW"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL4Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL4Step") = some ("measL4Step", d)
      ∧ d.params = ["wW", "fW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [.var "wW"]))
              (SExpr.mul (.lit 5) (.var "fW")))
            (.lit 4))
          (SExpr.app "toffVent" [.var "wW"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ TEN LEFT-ASSOCIATED SUMMANDS.  The `resource` line reads left to right and the parser
    associates left, so the term below is `((((((((a+b)+c)+d)+e)+f)+g)+h)+i)+j` — nine `.add`s,
    which is exactly the nine nested `evalF_add_nat`s the value lemma spends. -/
theorem gCliffL4Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL4Step") = some ("cliffL4Step", d)
      ∧ d.params = ["wW", "fW", "tr", "tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.add
                      (SExpr.add
                        (SExpr.add
                          (SExpr.mul (.lit 2) (.var "wW"))
                          (SExpr.app "cliffLk"
                            [.var "wW", SExpr.add (.var "fW") (.lit 1), .var "tOff"]))
                        (SExpr.app "cliffAdd" [SExpr.add (.var "fW") (.lit 1)]))
                      (SExpr.mul (.lit 2) (SExpr.add (.var "fW") (.lit 1))))
                    (SExpr.app "cliffBack" [.var "fW", .var "tr"]))
                  (SExpr.app "cliffLk"
                    [.var "wW", SExpr.add (.var "fW") (.lit 1),
                     SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (.var "wW"))]))
                (SExpr.app "cliffCmp" [SExpr.add (.var "fW") (.lit 1)]))
              (SExpr.mul (.lit 2) (SExpr.add (.var "fW") (.lit 1))))
            (SExpr.app "cliffVent"
              [.var "wW", SExpr.add (.var "fW") (.lit 1),
               SExpr.mul (.var "tOff") (.lit 4096)]))
          (SExpr.mul (.lit 3)
            (SExpr.app "czVent"
              [.var "wW", SExpr.add (.var "fW") (.lit 1),
               SExpr.mul (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (.var "wW")))
                 (.lit 4096)])) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §26b THE TWO BINDER FACTS, EXTRACTED ONCE

`czVent`'s body is a `Σ b . Σ mL . …`, so its cell is read under TWO prepended bindings and every
name the cell mentions (`n`, `tOff`, and `b` itself, from inside `mL`) has to be looked up PAST
them.  §12b's `gPopCountBelow_app_value` inlines this as a local `hshadow`; a double `Σ` needs it
four times, so it is a lemma here. -/

theorem lookupVar_withVar_of_ne (c : Ctx) (v s : String) (z w : ℂ)
    (hne : (v == s) = false) (hz : c.lookupVar s = z) :
    (c.withVar v w).lookupVar s = z := by
  simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, hne]
  exact hz

theorem lookupVar_withVar_self (c : Ctx) (v : String) (w : ℂ) :
    (c.withVar v w).lookupVar v = w := by
  simp [Ctx.withVar, Ctx.lookupVar]

/-! ### §26c THE FOUR LEAVES — `cliffCmp`, `cliffPPTotal`, `toffVent`, `czVent` -/

/-- ★★★ `cliffCmp(n) = 13·n − 3`, at an arbitrary argument and an arbitrary `Ctx`.
    ⚠ THE ℕ-MONUS IS A HYPOTHESIS, NOT A HOPE: `evalF` subtracts in ℂ and ℕ truncates at zero, so
    `3 ≤ 13·n` is load-bearing exactly as `cliffAdd_app_value`'s `15 ≤ 14·n` is.  Both call sites
    (`cliffL4Step`, `cliffU3Step`) spell the argument `fW+1` / `ellW+1` with `1 ≤ f` in the block's
    own `requires`, so it discharges by `omega`. -/
theorem cliffCmp_app_value (F : Nat) (c : Ctx) (nE : SExpr) (nv : Nat)
    (hn : SExpr.evalF gDefs F c nE = ((nv : ℕ) : ℂ)) (h3 : 3 ≤ 13 * nv) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "cliffCmp" [nE]) = ((13 * nv - 3 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffCmp_lookup
  rw [evalF_app_any gDefs F c "cliffCmp" "cliffCmp" [nE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with
      vars := (["n"].zip ([nE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  exact evalF_sub_nat gDefs F c1 _ _ _ 3 h3
    (evalF_mul_nat gDefs F c1 _ _ 13 _ (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hn1]))
    (evalF_lit_any _ _ _ _)

/-- ★★★ `cliffPPTotal(k)`, **STANDALONE**.  ⚠ §20g proves this expression only INSIDE `cliffLk`'s
    callee context, where the argument is fixed to `.var "a"`; `cliffVent` needs it at TWO different
    arguments (`n // 2` and `n − n // 2`) in the SAME context, so the inlined version cannot be
    spent and this lemma is a real addition, not a copy. -/
theorem cliffPPTotal_app_value (F : Nat) (c : Ctx) (kE : SExpr) (kv : Nat)
    (hk : SExpr.evalF gDefs F c kE = ((kv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "cliffPPTotal" [kE])
      = ((cliffPPTotalN kv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffPPTotal_lookup
  have h1 : kv < 2 ^ kv := pp_lt_two_pow kv
  rw [evalF_app_any gDefs F c "cliffPPTotal" "cliffPPTotal" [kE] d hfind, hparams, hbody,
      cliffPPTotalN]
  set c1 : Ctx := { c with
      vars := (["k"].zip ([kE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hk1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hk]
  exact evalF_add_nat gDefs F c1 _ _ (5 * (2 ^ kv - kv - 1) + 2 * kv) 2
    (evalF_add_nat gDefs F c1 _ _ (5 * (2 ^ kv - kv - 1)) (2 * kv)
      (evalF_mul_nat gDefs F c1 _ _ 5 (2 ^ kv - kv - 1) (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs F c1 _ _ (2 ^ kv - kv) 1 (by omega)
          (evalF_sub_nat gDefs F c1 _ _ (2 ^ kv) kv (by omega)
            (evalF_pow_nat gDefs F c1 _ _ 2 kv (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hk1]))
            (by rw [evalF_var_any, hk1]))
          (evalF_lit_any _ _ _ _)))
      (evalF_mul_nat gDefs F c1 _ _ 2 kv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hk1])))
    (evalF_lit_any _ _ _ _)

/-- ★★★ `toffVent(n) = toffLk(n // 2) + toffLk(n − n // 2)`, at an arbitrary argument and `Ctx`.

⚠⚠ **`//` PARSES TO `SExpr.fdiv`, AND `evalF_fdiv_nat` FLOORS.**  That is why this lemma is SOUND
AT ODD WIDTHS in a way a `/`-written line would not be: at `n = 5` the two half-brackets are
`toffLk(2)` and `toffLk(3)`, not two copies of `toffLk(2.5)` rounded some other way, and the ℕ
answer `n − n/2` is the honest complement of `n/2` for every `n`.  The `n / 2 ≤ n` side condition
of the `sub` is `Nat.div_le_self`, which holds unconditionally — so this lemma carries **no width
hypothesis at all**.  ★ `2 ≤ w4` is needed by the CIRCUIT half; the spec half does not want it. -/
theorem toffVent_app_value (F : Nat) (c : Ctx) (nE : SExpr) (nv : Nat)
    (hn : SExpr.evalF gDefs (F + 1) c nE = ((nv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "toffVent" [nE]) = ((toffVentN nv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffVent_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "toffVent" "toffVent" [nE] d hfind, hparams, hbody,
      toffVentN]
  set c1 : Ctx := { c with
      vars := (["n"].zip ([nE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hlo : SExpr.evalF gDefs F c1 (SExpr.fdiv (.var "n") (.lit 2)) = ((nv / 2 : ℕ) : ℂ) :=
    evalF_fdiv_nat gDefs F c1 _ _ nv 2 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs F c1 (SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2)))
      = ((nv - nv / 2 : ℕ) : ℂ) :=
    evalF_sub_nat gDefs F c1 _ _ nv (nv / 2) (Nat.div_le_self nv 2)
      (by rw [evalF_var_any, hn1]) hlo
  exact evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ (nv / 2) - nv / 2 - 1)
    (2 ^ (nv - nv / 2) - (nv - nv / 2) - 1)
    (toffLk_app_value F c1 _ (nv / 2) hlo)
    (toffLk_app_value F c1 _ (nv - nv / 2) hhi)

/-- ★★★★★★ **`czVent(n, W, tOff)` — A DOUBLE `Σ`, AND THE SECOND TABLE-READING LINE IN THIS FILE.**

`Σ b < W . Σ mL < 2^(n//2) . popCountBelow(2^(n − n//2), Tbar[tOff + b·2^(n//2) + mL])`.

★ NO NEW RULE.  `evalF_app_sum_nat` peels the `define` AND the outer `Σ` in one step;
`evalF_sum_nat` takes the inner `Σ`; `gPopCountBelow_app_value` prices the cell; and
`sum_map_range_eq_finset_sum` moves the `List`-fold answer to the `Finset.range` form `czVentN` is
written in.  All four predate this section.

⚠⚠ **THE TABLE IS `Tbar`, NOT `Tanf`.**  `cxTable` reads `Tanf`; this reads `Tbar`.  A context that
carries only one of them makes the OTHER line read `0` silently — which is why §26e's `gCtxL4S`
carries both and §26f exercises the `Tbar` channel on purpose. -/
theorem czVent_app_value (F : Nat) (c : Ctx) (nE WE TE : SExpr) (nv Wv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ))
    (hn : SExpr.evalF gDefs (F + 2) c nE = ((nv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 2) c TE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "czVent" [nE, WE, TE])
      = ((czVentN (nv / 2) (nv - nv / 2) Wv tv tb : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCzVent_lookup
  set c1 : Ctx := calleeCtx gDefs (F + 2) c d [nE, WE, TE] with hc1
  have hvn : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hn]
  have hvW : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hW]
  have hvT : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  refine Eq.trans (evalF_app_sum_nat gDefs (F + 2) c "czVent" "czVent" [nE, WE, TE] d "b"
    _ _ Wv (fun b => czTableN (nv / 2) (nv - nv / 2) (tv + b * 2 ^ (nv / 2)) tb)
    hfind hbody ?_ ?_) ?_
  · rw [← hc1, evalF_var_any, hvW]; exact toN_of_natCast _
  · intro i _
    rw [← hc1]
    set c2 : Ctx := c1.withVar "b" ((i : Nat) : ℂ) with hc2
    have hn2 : c2.lookupVar "n" = ((nv : ℕ) : ℂ) :=
      lookupVar_withVar_of_ne c1 "b" "n" _ _ (by decide) hvn
    have hT2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) :=
      lookupVar_withVar_of_ne c1 "b" "tOff" _ _ (by decide) hvT
    have hb2 : c2.lookupVar "b" = ((i : Nat) : ℂ) := lookupVar_withVar_self c1 "b" _
    have harr2 : ∀ j, c2.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := fun j => harr1 j
    refine Eq.trans (evalF_sum_nat gDefs (F + 2) c2 "mL" _ _ (2 ^ (nv / 2))
      (fun j => popCount (tb (tv + i * 2 ^ (nv / 2) + j)) (2 ^ (nv - nv / 2))) ?_ ?_) ?_
    · rw [evalF_pow_nat gDefs (F + 2) c2 _ _ 2 (nv / 2) (evalF_lit_any _ _ _ _)
        (evalF_fdiv_nat gDefs (F + 2) c2 _ _ nv 2 (by rw [evalF_var_any, hn2])
          (evalF_lit_any _ _ _ _))]
      exact toN_of_natCast _
    · intro j _
      set c3 : Ctx := c2.withVar "mL" ((j : ℕ) : ℂ) with hc3
      have hn3 : c3.lookupVar "n" = ((nv : ℕ) : ℂ) :=
        lookupVar_withVar_of_ne c2 "mL" "n" _ _ (by decide) hn2
      have hT3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) :=
        lookupVar_withVar_of_ne c2 "mL" "tOff" _ _ (by decide) hT2
      have hb3 : c3.lookupVar "b" = ((i : Nat) : ℂ) :=
        lookupVar_withVar_of_ne c2 "mL" "b" _ _ (by decide) hb2
      have hm3 : c3.lookupVar "mL" = ((j : ℕ) : ℂ) := lookupVar_withVar_self c2 "mL" _
      have harr3 : ∀ k, c3.lookupArr "Tbar" k = ((tb k : ℕ) : ℂ) := fun k => harr2 k
      refine gPopCountBelow_app_value F c3 _ _ (2 ^ (nv - nv / 2))
        (tb (tv + i * 2 ^ (nv / 2) + j)) ?_ ?_
      · exact evalF_pow_nat gDefs (F + 1) c3 _ _ 2 (nv - nv / 2) (evalF_lit_any _ _ _ _)
          (evalF_sub_nat gDefs (F + 1) c3 _ _ nv (nv / 2) (Nat.div_le_self nv 2)
            (by rw [evalF_var_any, hn3])
            (evalF_fdiv_nat gDefs (F + 1) c3 _ _ nv 2 (by rw [evalF_var_any, hn3])
              (evalF_lit_any _ _ _ _)))
      · rw [evalF_idx_any,
          evalF_add_nat gDefs (F + 1) c3 _ _ (tv + i * 2 ^ (nv / 2)) j
            (evalF_add_nat gDefs (F + 1) c3 _ _ tv (i * 2 ^ (nv / 2))
              (by rw [evalF_var_any, hT3])
              (evalF_mul_nat gDefs (F + 1) c3 _ _ i (2 ^ (nv / 2))
                (by rw [evalF_var_any, hb3])
                (evalF_pow_nat gDefs (F + 1) c3 _ _ 2 (nv / 2) (evalF_lit_any _ _ _ _)
                  (evalF_fdiv_nat gDefs (F + 1) c3 _ _ nv 2 (by rw [evalF_var_any, hn3])
                    (evalF_lit_any _ _ _ _)))))
            (by rw [evalF_var_any, hm3]),
          show toN (((tv + i * 2 ^ (nv / 2) + j : ℕ) : ℂ)) = tv + i * 2 ^ (nv / 2) + j from
            toN_of_natCast _]
        exact harr3 _
    -- ⚠ `simp only`, NOT `rw`: `evalF_app_sum_nat` hands the cell back as `g i` with `g` still a
    -- LAMBDA, so `czTableN` does not occur SYNTACTICALLY and `rw` refuses.  `simp only` beta-reduces
    -- first.  (The outer sum below has no redex and `rw` is fine there.)
    · simp only [czTableN, sum_map_range_eq_finset_sum]
  · rw [czVentN]

/-! ### §26d `cliffVent`, THE TWO STEP TALLIES, AND `cliffL4Step` -/

/-- ★★★★ `cliffVent(n, W, tOff) = cliffPPTotal(n//2) + cliffPPTotal(n − n//2) + 3·czVent(…)`.
    ⚠ THE `3·` IS HERE AND NOT INSIDE `czVentN`: `czVent` counts CZ GATES and one CZ prices to
    THREE Cliffords (§25, measured on the elaborate), so both sides multiply by three in the same
    place and the two counters can be compared key by key. -/
theorem cliffVent_app_value (F : Nat) (c : Ctx) (nE WE TE : SExpr) (nv Wv tv : Nat)
    (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ))
    (hn : SExpr.evalF gDefs (F + 3) c nE = ((nv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 3) c WE = ((Wv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 3) c TE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffVent" [nE, WE, TE])
      = ((cliffPPTotalN (nv / 2) + cliffPPTotalN (nv - nv / 2)
            + 3 * czVentN (nv / 2) (nv - nv / 2) Wv tv tb : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffVent_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "cliffVent" "cliffVent" [nE, WE, TE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["n", "W", "tOff"].zip
        ([nE, WE, TE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hW1 : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hT1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  have hlo : SExpr.evalF gDefs (F + 2) c1 (SExpr.fdiv (.var "n") (.lit 2))
      = ((nv / 2 : ℕ) : ℂ) :=
    evalF_fdiv_nat gDefs (F + 2) c1 _ _ nv 2 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs (F + 2) c1
      (SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2))) = ((nv - nv / 2 : ℕ) : ℂ) :=
    evalF_sub_nat gDefs (F + 2) c1 _ _ nv (nv / 2) (Nat.div_le_self nv 2)
      (by rw [evalF_var_any, hn1]) hlo
  exact evalF_add_nat gDefs (F + 3) c1 _ _
    (cliffPPTotalN (nv / 2) + cliffPPTotalN (nv - nv / 2))
    (3 * czVentN (nv / 2) (nv - nv / 2) Wv tv tb)
    (evalF_add_nat gDefs (F + 3) c1 _ _ (cliffPPTotalN (nv / 2))
      (cliffPPTotalN (nv - nv / 2))
      (cliffPPTotal_app_value (F + 2) c1 _ (nv / 2) hlo)
      (cliffPPTotal_app_value (F + 2) c1 _ (nv - nv / 2) hhi))
    (evalF_mul_nat gDefs (F + 3) c1 _ _ 3 _ (evalF_lit_any _ _ _ _)
      (czVent_app_value F c1 _ _ _ nv Wv tv tb harr1
        (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hW1])
        (by rw [evalF_var_any, hT1])))

/-- ★ `toffL4Step(wW, fW) = 2·toffLk(wW) + 3·fW + 1 + toffVent(wW)`, at arbitrary arguments.
    Stated at a fully general `fW` — `gLoop4Step` instantiates it at `e+1`, but `toffL4`'s
    `WF·toffL4Step(wW, fW)` wants it with `fW` left alone. -/
theorem toffL4Step_app_value (F : Nat) (c : Ctx) (wE fE : SExpr) (wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 2) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "toffL4Step" [wE, fE])
      = ((2 * (2 ^ wv - wv - 1) + 3 * fv + 1 + toffVentN wv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL4Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "toffL4Step" "toffL4Step" [wE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "fW"].zip ([wE, fE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 3 * fv + 1) (toffVentN wv)
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 3 * fv) 1
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1)) (3 * fv)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ wv - wv - 1) (evalF_lit_any _ _ _ _)
          (toffLk_app_value (F + 1) c1 _ wv (by rw [evalF_var_any, hw1])))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 3 fv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hf1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ wv (by rw [evalF_var_any, hw1]))

/-- ★ `measL4Step(wW, fW) = 2·toffLk(wW) + 5·fW + 4 + toffVent(wW)`.  ⚠ SAME `toffVent` TERM as
    the Toffoli line: a lookup's measurement count equals its Toffoli count, and the vent's two
    half-brackets are measured exactly as often as they are opened.  The lines differ ONLY in
    `3·fW + 1` vs `5·fW + 4` — the `+3 fW` and `+3` of the extra `H`/`measure`/`when` spine. -/
theorem measL4Step_app_value (F : Nat) (c : Ctx) (wE fE : SExpr) (wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 2) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "measL4Step" [wE, fE])
      = ((2 * (2 ^ wv - wv - 1) + 5 * fv + 4 + toffVentN wv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL4Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "measL4Step" "measL4Step" [wE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "fW"].zip ([wE, fE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 5 * fv + 4) (toffVentN wv)
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 5 * fv) 4
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1)) (5 * fv)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ wv - wv - 1) (evalF_lit_any _ _ _ _)
          (toffLk_app_value (F + 1) c1 _ wv (by rw [evalF_var_any, hw1])))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 5 fv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hf1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ wv (by rw [evalF_var_any, hw1]))

-- ⚠ `set_option … in` GOES BEFORE THE DOCSTRING, NOT BETWEEN IT AND THE `theorem` — Lean reports
-- the latter as `unexpected token 'set_option'; expected 'lemma'`, which names neither.
set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`cliffL4Step(wW, fW, tr, tOff)` — TEN SUMMANDS, NINE NESTED `evalF_add_nat`s, AT AN
    ARBITRARY `Ctx` AND ARBITRARY ARGUMENT `SExpr`s, WITH BOTH TABLES ON THE `Ctx.arrs` CHANNEL.**

★ THE ANSWER IS `l4StepCost`'s OWN `cliff` FIELD — the very vector §25's `gLoop4Step_elab_cost`
proves of the elaborated circuit.  The two halves of the column therefore meet on a term, not on a
transcription.

⚠ WRITTEN AT `fW = e + 1`, exactly as §22's `cliffL3Step_app_value` is.  That is not a loss of
generality: `1 ≤ f` is the block's own `requires`, and it is what makes `cliffAdd(fW+1)`'s
`14·(e+2) − 15` and `cliffCmp(fW+1)`'s `13·(e+2) − 3` honest ℕ subtractions rather than clamped
ones.  Both are restated as `14·e + 13` / `13·e + 23` right where they are produced, so the chain
lands on `l4StepCost` literally and no arithmetic is deferred to the end.

⚠ THE SAME SUB-EXPRESSION AT TWO FUELS.  `.add`/`.mul` do not spend fuel but `.app` does, so
`fW + 1` is read at `F+3` inside `cliffLk`/`cliffAdd`/`cliffCmp`/`cliffVent`/`czVent` and at `F+4`
inside the two bare `2·(fW+1)`s.  One `have` cannot serve both — a fuel mismatch here is a TYPE
error, not a wrong number. -/
theorem cliffL4Step_app_value (F : Nat) (c : Ctx) (wE fE trE tE : SExpr)
    (wv e trv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 4) c wE = ((wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 4) c fE = (((e + 1 : ℕ)) : ℂ))
    (htr : SExpr.evalF gDefs (F + 4) c trE = ((trv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 4) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "cliffL4Step" [wE, fE, trE, tE])
      = (((l4StepCost wv e tv trv tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL4Step_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "cliffL4Step" "cliffL4Step" [wE, fE, trE, tE] d hfind,
      hparams, hbody, l4StepCost]
  set c1 : Ctx := { c with vars :=
      (["wW", "fW", "tr", "tOff"].zip
        ([wE, fE, trE, tE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hf1 : c1.lookupVar "fW" = (((e + 1 : ℕ)) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  have htr1 : c1.lookupVar "tr" = ((trv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, htr]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  -- `fW + 1` at the two fuels it is read at
  have he3 : SExpr.evalF gDefs (F + 3) c1 (SExpr.add (.var "fW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, hf1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  have he4 : SExpr.evalF gDefs (F + 4) c1 (SExpr.add (.var "fW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, hf1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  -- the second cube's offset, `tOff + 2^wW`
  have ht2 : SExpr.evalF gDefs (F + 3) c1
      (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (.var "wW"))) = (((tv + 2 ^ wv : ℕ)) : ℂ) :=
    evalF_add_nat gDefs (F + 3) c1 _ _ tv (2 ^ wv) (by rw [evalF_var_any, ht1])
      (evalF_pow_nat gDefs (F + 3) c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hw1]))
  -- ⚠ the two ℕ-monus lines, restated where they are produced
  -- ⚠ `Eq.trans` + `Nat.cast_inj`, NOT `rw … ; congr 1 ; omega`: `14·(e+2) − 15` and `14·e + 13`
  -- turn out to be DEFEQ (`Nat.mul` recurses on its second argument and `Nat.sub` peels 15
  -- successors), so `rw`'s own closing `rfl` fires and any tactic after it reports **"No goals to
  -- be solved"** — which reads as an arithmetic failure and is not one.  This form is correct
  -- whether or not the two are defeq.
  have hadd : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffAdd" [SExpr.add (.var "fW") (.lit 1)]) = (((14 * e + 13 : ℕ)) : ℂ) :=
    Eq.trans (cliffAdd_app_value (F + 3) c1 _ (e + 2) he3 (by omega))
      (Nat.cast_inj.mpr (by omega))
  have hcmp : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffCmp" [SExpr.add (.var "fW") (.lit 1)]) = (((13 * e + 23 : ℕ)) : ℂ) :=
    Eq.trans (cliffCmp_app_value (F + 3) c1 _ (e + 2) he3 (by omega))
      (Nat.cast_inj.mpr (by omega))
  exact evalF_add_nat gDefs (F + 4) c1 _ _ _
      (3 * czVentN (wv / 2) (wv - wv / 2) (e + 2) ((tv + 2 ^ wv) * 4096) tbar)
    (evalF_add_nat gDefs (F + 4) c1 _ _ _
        (cliffPPTotalN (wv / 2) + cliffPPTotalN (wv - wv / 2)
          + 3 * czVentN (wv / 2) (wv - wv / 2) (e + 2) (tv * 4096) tbar)
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ (13 * e + 23)
          (evalF_add_nat gDefs (F + 4) c1 _ _ _
              ((lookupPPCost wv (e + 2) (tv + 2 ^ wv) tanf).cliff)
            (evalF_add_nat gDefs (F + 4) c1 _ _ _
                (2 * popCount trv (e + 1 + 1) + 14 * (e + 1) + 2)
              (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
                (evalF_add_nat gDefs (F + 4) c1 _ _ _ (14 * e + 13)
                  (evalF_add_nat gDefs (F + 4) c1 _ _ (2 * wv)
                      ((lookupPPCost wv (e + 2) tv tanf).cliff)
                    (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
                      (by rw [evalF_var_any, hw1]))
                    (cliffLk_app_value F c1 _ _ _ wv (e + 2) tv tanf hanf1
                      (by rw [evalF_var_any, hw1]) he3 (by rw [evalF_var_any, ht1])))
                  hadd)
                (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
              (cliffBack_app_value (F + 1) c1 _ _ (e + 1) trv
                (by rw [evalF_var_any, hf1]) (by rw [evalF_var_any, htr1])))
            (cliffLk_app_value F c1 _ _ _ wv (e + 2) (tv + 2 ^ wv) tanf hanf1
              (by rw [evalF_var_any, hw1]) he3 ht2))
          hcmp)
        (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
      (cliffVent_app_value F c1 _ _ _ wv (e + 2) (tv * 4096) tbar hbar1
        (by rw [evalF_var_any, hw1]) he3
        (evalF_mul_nat gDefs (F + 3) c1 _ _ tv 4096 (by rw [evalF_var_any, ht1])
          (evalF_lit_any _ _ _ _))))
    (evalF_mul_nat gDefs (F + 4) c1 _ _ 3 _ (evalF_lit_any _ _ _ _)
      (czVent_app_value (F + 1) c1 _ _ _ wv (e + 2) ((tv + 2 ^ wv) * 4096) tbar hbar1
        (by rw [evalF_var_any, hw1]) he3
        (evalF_mul_nat gDefs (F + 3) c1 _ _ (tv + 2 ^ wv) 4096 ht2
          (evalF_lit_any _ _ _ _))))

/-! ### §26e ★★★ **`gCtxL4S` — THE FIRST CONTEXT IN THIS FILE CARRYING *TWO* ARRAY CHANNELS**

⚠⚠ **NO EXISTING CONTEXT HERE WOULD DO, AND THAT IS A REAL GAP AND NOT A COPY JOB.**  `gCtxPP`
(§20h) and `gCtxL3S` (§22d) each set `arrs := [("Tanf", …)]` — ONE channel — because every line they
serve reads `cxTable`, which reads `Tanf`.  `cliffL4Step` reads **both**: `cliffLk` → `cxTable` →
`Tanf[·]`, and `cliffVent`/`czVent` → `Tbar[·]`.

★ AND THE FAILURE MODE IF ONLY ONE WERE CARRIED IS SILENT, NOT LOUD.  `Ctx.lookupArr` is
`(arrs.find? …).getD (fun _ => 0)`: a missing channel reads **zero at every index**, so a column
proved at a one-table context would be TRUE and would test NOTHING about the other table — exactly
the defect §19 measured for `ctxOf` (`ctxOf_has_no_array_channel`).  §26f exercises the `Tbar`
channel on purpose for that reason.

⚠ The four VARIABLES are the four the `resource` block names — `w4`, `f`, `trunc`, `tOff` — read
off `70_Gidney2025.prog:846-850`, not guessed. -/
noncomputable def gCtxL4S (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim [("w4", w4), ("f", f), ("trunc", trunc), ("tOff", tOff)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxL4S_vars (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w4", ((w4 : ℕ) : ℂ)), ("f", ((f : ℕ) : ℂ))
      , ("trunc", ((trunc : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

/-- ★★ **BOTH TABLES ARE REACHABLE, AND THEY ARE DIFFERENT FUNCTIONS.**  The second conjunct is
    the one that would have been false had `arrs` been written with a single entry, or with the
    same name twice. -/
theorem gCtxL4S_arrs (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxL4S]

theorem look_l4w (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "w4" = ((w4 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

theorem look_l4f (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "f" = ((f : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

theorem look_l4tr (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "trunc" = ((trunc : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

theorem look_l4t (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

/-! ### §26f ⚠⚠ THE CONTROLS — SATISFIABILITY, AND THE TABLE-NOT-BLIND CHECK

⚠ AN UNSATISFIABLE HYPOTHESIS PASSES EVERY GATE, and a lemma that is only ever about `0` tests
nothing.  Each lemma above is exercised below at a CONCRETE point with a NONZERO answer. -/

/-- ★ the five leaf lines, at `w4 = 4`, `f = 2`, `Tbar = id`, `W = 3`, `tOff = 0`.  Every number is
    nonzero and no two of them coincide. -/
theorem vent_spec_leaves_are_satisfiable :
    (13 * 5 - 3 : Nat) = 62
  ∧ cliffPPTotalN 3 = 28
  ∧ toffVentN 5 = 5
  ∧ czVentN 2 2 3 0 (fun i => i) = 20
  ∧ (cliffPPTotalN 2 + cliffPPTotalN 2 + 3 * czVentN 2 2 3 0 (fun i => i)) = 82
  ∧ (2 * (2 ^ 4 - 4 - 1) + 3 * 2 + 1 + toffVentN 4 : Nat) = 31
  ∧ (2 * (2 ^ 4 - 4 - 1) + 5 * 2 + 4 + toffVentN 4 : Nat) = 38 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- ★★ **`cliffL4Step`'s ANSWER IS A SPECIFIC, LARGE, NONZERO NUMBER.**  At `w4 = 4`, `e = 1`
    (i.e. `f = 2`), `tOff = 0`, `trunc = 3`, `Tanf = Tbar = id`: `437` Cliffords, of which the two
    `cliffLk` cubes contribute `89` each and the two vent bands `82 + 60`.  ⚠ A step that priced to
    zero — or whose vent terms priced to zero — would satisfy the column and test nothing. -/
theorem cliffL4Step_value_is_nonzero_and_measured :
    (l4StepCost 4 1 0 3 (fun i => i) (fun i => i)).cliff = 437
  ∧ (l4StepCost 4 1 0 3 (fun i => i) (fun i => i)).toff = 31
  ∧ (l4StepCost 4 1 0 3 (fun i => i) (fun i => i)).meas = 38 :=
  ⟨by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **THE TABLE-NOT-BLIND CONTROL — `czVent` MUST MOVE WITH `Tbar`.**

A latent `3*czUnlookup` defect in the sibling paper was **invisible at `Tbar ≡ 0`** and had to be
exercised on purpose.  This states the same `czVent` application, at the SAME context shape and the
SAME arguments, against two different tables, and the values differ: `20` against `Tbar = id`, `0`
against `Tbar ≡ 0`.  ★ Both go through `czVent_app_value` itself — the control tests the LEMMA, not
a re-derivation of `czVentN`. -/
theorem czVent_app_value_is_not_table_blind (dim w4 f trunc tOff : Nat) (tanf : Nat → Nat) :
    SExpr.evalF gDefs 64 (gCtxL4S dim w4 f trunc tOff tanf (fun i => i))
        (SExpr.app "czVent" [.lit 4, .lit 3, .lit 0]) = ((20 : ℕ) : ℂ)
  ∧ SExpr.evalF gDefs 64 (gCtxL4S dim w4 f trunc tOff tanf (fun _ => 0))
        (SExpr.app "czVent" [.lit 4, .lit 3, .lit 0]) = ((0 : ℕ) : ℂ) := by
  constructor
  · rw [show (64 : Nat) = 61 + 3 from rfl,
        czVent_app_value 61 _ _ _ _ 4 3 0 (fun i => i)
          (fun j => (gCtxL4S_arrs dim w4 f trunc tOff tanf (fun i => i) j).2)
          (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)]
    congr 1
  · rw [show (64 : Nat) = 61 + 3 from rfl,
        czVent_app_value 61 _ _ _ _ 4 3 0 (fun _ => 0)
          (fun j => (gCtxL4S_arrs dim w4 f trunc tOff tanf (fun _ => 0) j).2)
          (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)]
    congr 1

/-- ⚠ …and the two are genuinely different values, stated as a `≠` so that a future edit collapsing
    the `Tbar` channel is a BUILD FAILURE and not a quieter number. -/
theorem czVent_app_value_moves_with_the_table (dim w4 f trunc tOff : Nat) (tanf : Nat → Nat) :
    SExpr.evalF gDefs 64 (gCtxL4S dim w4 f trunc tOff tanf (fun i => i))
        (SExpr.app "czVent" [.lit 4, .lit 3, .lit 0])
      ≠ SExpr.evalF gDefs 64 (gCtxL4S dim w4 f trunc tOff tanf (fun _ => 0))
        (SExpr.app "czVent" [.lit 4, .lit 3, .lit 0]) := by
  obtain ⟨h1, h2⟩ := czVent_app_value_is_not_table_blind dim w4 f trunc tOff tanf
  rw [h1, h2]
  norm_num

/-- ⚠ AND THE `Tanf` CHANNEL IS LOAD-BEARING TOO, in the SAME term: `cliffL4Step`'s two `cliffLk`
    cubes read `Tanf`, and `l4StepCost` moves when `Tanf` does with `Tbar` held fixed.  Together
    with the previous control this says the step's Clifford line sees BOTH tables — which is the
    whole reason `gCtxL4S` needed two channels. -/
theorem l4StepCost_moves_with_each_table_separately :
    (l4StepCost 4 1 0 3 (fun i => i) (fun _ => 0)).cliff
      ≠ (l4StepCost 4 1 0 3 (fun _ => 0) (fun _ => 0)).cliff
  ∧ (l4StepCost 4 1 0 3 (fun _ => 0) (fun i => i)).cliff
      ≠ (l4StepCost 4 1 0 3 (fun _ => 0) (fun _ => 0)).cliff :=
  ⟨by decide, by decide⟩

/-! ### §26g ★★★★★★ **`gLoop4Step` — THE EIGHTEENTH COLUMN, WELDED**

§25 proved the circuit half (`gLoop4Step_elab_cost`, fuel `f + 32`); §26a-f built the spec half's
vocabulary.  They meet here, and they meet on `l4StepCost` — the SAME term on both sides, so the
weld is a composition and not a transcription. -/

qparmspec_def gL4StepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop4Step"

theorem gLoop4Step_resource_is_the_parse :
    gL4StepReq.resource =
      [ (ResKey.toffoli, .app "toffL4Step" [.var "w4", .var "f"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL4Step" [.var "w4", .var "f"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL4Step" [.var "w4", .var "f"])
      , (ResKey.clifford,
          .app "cliffL4Step" [.var "w4", .var "f", .var "trunc", .var "tOff"]) ] := rfl

/-- ★ FIVE keys, all five `specCostOK`-constrained, and — as in §22 — **no hypothesis at all on the
    SPEC side**.  Writing `f = e + 1` is what buys that: it is the block's own `1 ≤ f`, and it makes
    `cliffAdd(f+1)`'s `14·(e+2) − 15` and `cliffCmp(f+1)`'s `13·(e+2) − 3` honest ℕ subtractions.
    ⚠ `2 ≤ w4` is spent on the CIRCUIT half only (`lookupPP`'s `1 ≤ a`); `toffVent` needs no width
    hypothesis at all, because `n/2 ≤ n` holds for every `n`. -/
theorem gLoop4Step_R_count_parsed (dim w4 e trv tv : Nat) (tanf tbar : Nat → Nat) :
    specCostOK gL4StepReq gDefs 64 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar)
      (l4StepCost w4 e tv trv tanf tbar) := by
  intro key val hmem
  rw [gLoop4Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hw : SExpr.evalF gDefs 63 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar) (SExpr.var "w4")
      = ((w4 : ℕ) : ℂ) := by rw [evalF_var_any, look_l4w]
  have hf : SExpr.evalF gDefs 63 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar) (SExpr.var "f")
      = (((e + 1 : ℕ)) : ℂ) := by rw [evalF_var_any, look_l4f]
  have htoff : SExpr.evalF gDefs 64 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar)
      (.app "toffL4Step" [.var "w4", .var "f"])
      = (((l4StepCost w4 e tv trv tanf tbar).toff : ℕ) : ℂ) := by
    simp only [l4StepCost]
    exact toffL4Step_app_value 61 _ _ _ w4 (e + 1) hw hf
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    simp only [l4StepCost]
  · refine toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).rot) ?_
    rw [evalF_lit_any]
    simp [l4StepCost]
  · refine toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).meas) ?_
    simp only [l4StepCost]
    exact measL4Step_app_value 61 _ _ _ w4 (e + 1) hw hf
  · exact toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).cliff)
      (cliffL4Step_app_value 59 _ _ _ _ _ w4 e trv tv tanf tbar
        (fun j => (gCtxL4S_arrs dim w4 (e + 1) trv tv tanf tbar j).1)
        (fun j => (gCtxL4S_arrs dim w4 (e + 1) trv tv tanf tbar j).2)
        (by rw [evalF_var_any, look_l4w]) (by rw [evalF_var_any, look_l4f])
        (by rw [evalF_var_any, look_l4tr]) (by rw [evalF_var_any, look_l4t]))

/-- ★★★★★★ **`gLoop4Step`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, against a REAL `Tanf` AND a REAL `Tbar`.

⚠⚠ THE `ArrEnv` IS LEFT GENERAL AND CONSTRAINED BY TWO `find?` HYPOTHESES, one per table.  §20i's
weld could hardcode `[("Tanf", tb)]` because `lookupPP` reads one table; a step that reads two must
say so, and the two `find?`s are what forbid an environment that carries only one.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits (`tbl:logical-costs`) and Additions|Lookups|Phaseups|Toffolis
(`tbl:subroutine-tallies`) — **no Clifford, T or measurement column exists in the paper**, so those
three keys say "the circuit agrees with our own `resource` line", never "the circuit agrees with
Gidney". -/
theorem gLoop4Step_R_count_parsed_holds (dim w4v e trv tv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (wE fE trE rbE abE adE pbE jE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval env aenv = w4v) (hfE : fE.eval env aenv = e + 1)
    (htrE : trE.eval env aenv = trv) (htE : tE.eval env aenv = tv)
    (hw : 2 ≤ w4v)
    -- ★ inherited from `gLoop4Step_elab_cost`: the flattened block lengthened the spine by four,
    --   and this is the slack that pays for it.  Fuel is the caller's free choice, so it costs
    --   nothing to supply — unlike four extra levels of elaboration depth.
    (hoff : 4 ≤ off) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 32) env
        (Circ.call "gLoop4Step" [wE, fE, trE, rbE, abE, adE, pbE, jE, tE, cbE] mm))
      gL4StepReq gDefs 64 (gCtxL4S dim w4v (e + 1) trv tv tanf tbar) :=
  Meaning.SpecCost.intro
    (gLoop4Step_elab_cost env env off wE fE trE rbE abE adE pbE jE tE cbE mm hm
      w4v e tv trv tanf tbar hanf hbar hwE hfE htrE htE hw hoff)
    (gLoop4Step_R_count_parsed dim w4v e trv tv tanf tbar)

/-- ⚠ ANTI-VACUITY, **INSIDE `gLoop4Step`'s OWN `requires`**, at the pre-flight's own admissible
    point `W4 = 2, ell = 2, j = 0, f = 2, trunc = 2000000, P = 1` widened to `w4 = 4`, with
    `i = 0`, `offL4 = 0` (a free program `param`, so this is a CHOICE and not a claim about a fixed
    constant), `resBase = accBase = 0`, `addrBase = 12`, `ppBase = 16`, `cb = 0`, `dim = 256`,
    `recTop = 64`, `acc < 2^(f+1) = 8`:

      `2 ≤ w4`                                        → `2 ≤ 4`                        ✓
      `1 ≤ f`                                         → `1 ≤ 2`                        ✓
      `0 < trunc`                                     → `0 < 2000000`                  ✓
      `ell + 1 ≤ W4*w4`                               → `3 ≤ 8`                        ✓
      `j < W4`                                        → `0 < 2`                        ✓
      `tOff = i*primeStride + offL4 + j*2*2^w4`       → `0 = 0 + 0 + 0`                ✓
      `acc + W4*(Mtrunc(765770679491,20) − 1) < trunc`→ `7 + 2*730294 < 2000000`       ✓
      `resBase ≤ accBase`                             → `0 ≤ 0`                        ✓
      `accBase + 3*(f+2) ≤ addrBase`                  → `0 + 12 = 12 ≤ 12`             ✓
      `addrBase + w4 ≤ ppBase`                        → `12 + 4 = 16 ≤ 16`             ✓
      `ppBase + 2^w4 ≤ dim`                           → `16 + 16 = 32 ≤ 256`           ✓
      `cb + 2*(2^w4−w4) + 5f + 2^(w4//2) + 2^(w4−w4//2) − w4 ≤ recTop`
                                                      → `0+24+10+4+4−4 = 38 ≤ 64`      ✓
      `recTop ≤ dim`                                  → `64 ≤ 256`                     ✓ -/
-- ⚠ OFFSET 0 → 4 (2026-09-01).  `gLoop4Step_elab_cost` now carries `4 ≤ f`: the flattened
--   `@ shift(accBase):` block lengthened the spine by four links, and the deepest cell needs that
--   slack.  At `off = 0` the theorem is genuinely unavailable — `4 ≤ 0` is false — so this witness
--   moves to the first offset where it holds.  ★ The FUEL is what it always effectively was
--   (`4 + 32 = 36`); only the bookkeeping is now honest about where the four came from.
theorem gLoop4Step_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i), ("Tbar", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i), ("Tbar", fun i => i)] (4 + 32) []
        (Circ.call "gLoop4Step"
          [.lit 4, .lit 2, .lit 2000000, .lit 0, .lit 0, .lit 12, .lit 16, .lit 0, .lit 0,
           .lit 0] MapExpr.idM))
      gL4StepReq gDefs 64 (gCtxL4S 256 4 2 2000000 0 (fun i => i) (fun i => i)) :=
  gLoop4Step_R_count_parsed_holds 256 4 1 2000000 0 (fun i => i) (fun i => i) [] 4
    [("Tanf", fun i => i), ("Tbar", fun i => i)]
    (.lit 4) (.lit 2) (.lit 2000000) (.lit 0) (.lit 0) (.lit 12) (.lit 16) (.lit 0) (.lit 0)
    (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)

/-- ★ …and the witness prices to a NONZERO vector on FOUR of the five keys.  The `433` decomposes
    as `8 + 89 + 27 + 6 + 30 + 89 + 36 + 6 + 82 + 60`: two `cxCascade(4)`, two `lookupPP(4, 3)`
    cubes reading a REAL `Tanf` (`65 + 24` each), one `cliffAdd(3)`, two `mxDescending(3)`, the
    inlined `gidneyModAddBack` (`0 + 28 + 2` — `trunc = 2000000` is divisible by `2^7`, so its
    popcount below bit 3 is **zero**), one `gidneyCompare(3)`, and the two vent bands `82` and `60`
    reading a REAL `Tbar`. -/
theorem gLoop4Step_witness_cost_is_nonzero :
    l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)
      = { t := 217, toff := 31, cliff := 433, meas := 38 } := by
  simp only [l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **AND BOTH TABLES ARE LOAD-BEARING, SEPARATELY.**  This is the control the sibling paper's
    latent `3*czUnlookup` defect needed and did not have: it was **invisible at `Tbar ≡ 0`**.

  `Tbar ≡ 0` alone drops `clifford` by `120` — the two vent bands' `3·czVent` terms, `60` each.
  `Tanf ≡ 0` alone drops it by `48` — the two `cxTable` terms, `Σ_{s<16} popCount(s,3) = 24` each.

★ THE TWO DEFICITS ARE DIFFERENT NUMBERS, so a column that read one table through the other's
  channel would not survive this check either. -/
theorem gLoop4Step_column_is_not_table_blind :
    (l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)).cliff = 433
  ∧ (l4StepCost 4 1 0 2000000 (fun i => i) (fun _ => 0)).cliff = 313
  ∧ (l4StepCost 4 1 0 2000000 (fun _ => 0) (fun i => i)).cliff = 385
  ∧ (l4StepCost 4 1 0 2000000 (fun _ => 0) (fun _ => 0)).cliff = 265 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN]; decide

/-- ⚠⚠ **THE VENT IS NOT FREE, AND IT IS NOT INVISIBLE.**  `toffVent` moves the Toffoli AND the
    measurement lines and NOT the Clifford line; `czVent` moves the Clifford line and NOT the
    Toffoli line.  Both are checked here because a ledger that folded them together would agree on
    the total and be wrong on both keys. -/
theorem gLoop4Step_vent_moves_the_right_keys :
    (l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)).toff
      = 2 * (2 ^ 4 - 4 - 1) + 3 * 2 + 1 + toffVentN 4
  ∧ toffVentN 4 = 2
  ∧ (l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)).toff
      = (l4StepCost 4 1 0 2000000 (fun _ => 0) (fun _ => 0)).toff :=
  ⟨rfl, by decide, rfl⟩

theorem gLoop4Step_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gLoop4Step"
        [.lit 4, .lit 2, .lit 2000000, .lit 0, .lit 0, .lit 12, .lit 16, .lit 0, .lit 0, .lit 0]
        MapExpr.idM) = none :=
  rfl

#print axioms gLoop4Step_resource_is_the_parse
#print axioms gLoop4Step_R_count_parsed
#print axioms gLoop4Step_R_count_parsed_holds
#print axioms gLoop4Step_column_is_satisfiable
#print axioms gLoop4Step_witness_cost_is_nonzero
#print axioms gLoop4Step_column_is_not_table_blind
#print axioms gLoop4Step_vent_moves_the_right_keys
#print axioms gLoop4Step_unelaborated_call_refuses_to_price

#print axioms gCliffCmp_lookup
#print axioms gToffVent_lookup
#print axioms gCzVent_lookup
#print axioms gCliffVent_lookup
#print axioms gToffL4Step_lookup
#print axioms gMeasL4Step_lookup
#print axioms gCliffL4Step_lookup
#print axioms cliffCmp_app_value
#print axioms cliffPPTotal_app_value
#print axioms toffVent_app_value
#print axioms czVent_app_value
#print axioms cliffVent_app_value
#print axioms toffL4Step_app_value
#print axioms measL4Step_app_value
#print axioms cliffL4Step_app_value
#print axioms gCtxL4S_arrs
#print axioms vent_spec_leaves_are_satisfiable
#print axioms cliffL4Step_value_is_nonzero_and_measured
#print axioms czVent_app_value_is_not_table_blind
#print axioms czVent_app_value_moves_with_the_table
#print axioms l4StepCost_moves_with_each_table_separately

#print axioms gLoop3_R_count_parsed_holds
#print axioms gLoop3_column_is_satisfiable
#print axioms gLoop3_witness_cost_is_nonzero
#print axioms gLoop3_unelaborated_call_refuses_to_price
#print axioms cliffL3_evalF
#print axioms toffL3_evalF
#print axioms measL3_evalF

#print axioms gLoop3_elab_cost
#print axioms accYSwapG_elab_cost
#print axioms cost_forRange_sum_bdd
#print axioms gLoop3Step_R_count_parsed_holds
#print axioms gLoop3Step_column_is_satisfiable
#print axioms gLoop3Step_witness_cost_is_nonzero
#print axioms gLoop3Step_column_is_not_table_blind
#print axioms l3StepCost_moves_with_modulus
#print axioms gLoop3Step_unelaborated_call_refuses_to_price
#print axioms gLoop3Step_elab_cost
#print axioms gidneyModAddSub_elab_cost
#print axioms gidneyModAddBackRec_elab_cost
#print axioms cliffL3Step_app_value
#print axioms cliffBack_app_value
#print axioms toffL3Step_app_value
#print axioms measL3Step_app_value

#print axioms gLoop1_R_count_parsed_holds
#print axioms gLoop1_column_is_satisfiable
#print axioms gLoop1_witness_cost_is_nonzero
#print axioms gLoop1_column_is_not_table_blind
#print axioms gLoop1_unelaborated_call_refuses_to_price
#print axioms gLoop1_elab_cost
#print axioms cliffL1_evalF
#print axioms toffL1_evalF
#print axioms measL1_evalF
#print axioms cliffLk_app_value
#print axioms toffLk_app_value
#print axioms l1_trip_lt
#print axioms gLookupPP_R_count_parsed_holds
#print axioms gLookupPP_column_is_satisfiable
#print axioms gLookupPP_witness_cost_is_nonzero
#print axioms gLookupPP_column_is_not_table_blind
#print axioms gLookupPP_channels_carry_one_table
#print axioms gLookupPP_unelaborated_call_refuses_to_price
#print axioms gLookupPP_elab_cost
#print axioms gLookupPP_table_cost
#print axioms gPowerProduct_elab_cost
#print axioms gPowerProductRelease_elab_cost
#print axioms cliffLk_evalF
#print axioms toffLk_evalF
#print axioms cxTable_app_value
#print axioms powerProduct_cost_at_four_widths
#print axioms powerProductRelease_cost_at_four_widths
#print axioms lookupPP_cliffPPTotal_at_four_widths
#print axioms ctxOf_has_no_array_channel
#print axioms lookupPP_table_is_load_bearing
#print axioms lookupPP_cxTable_is_the_only_table_term
#print axioms cost_unrollAsc_sum_bdd
#print axioms cost_call_forRange_sum_bdd
#print axioms cost_call_head_forRange_sum_bdd
#print axioms cif_fan_cost
#print axioms cif_fan_cost_is_satisfiable
#print axioms gQftMeasure_R_count_parsed_holds
#print axioms gQftMeasure_column_is_satisfiable
#print axioms gQftMeasure_elab_cost
#print axioms cliffQft_evalF
#print axioms cliffGrad_app_value
#print axioms gQftMeasure_min_guard_is_live
#print axioms gLoop2_cell_is_wrong_out_of_range
#print axioms cost_unrollAsc_sum_bdd_is_satisfiable
#print axioms gLoop2_R_count_parsed_holds
#print axioms gUnloop2_R_count_parsed_holds
#print axioms gLoop2_column_is_satisfiable
#print axioms gUnloop2_column_is_satisfiable
#print axioms gLoop2_elab_cost
#print axioms gUnloop2_elab_cost
#print axioms cliffL2_evalF
#print axioms cliffU2_evalF
#print axioms toffL2_evalF
#print axioms toffU2_evalF
#print axioms gLoop2_and_gUnloop2_differ
#print axioms gLoop2Step_R_count_parsed_holds
#print axioms gUnloop2Step_R_count_parsed_holds
#print axioms gLoop2Step_column_is_satisfiable
#print axioms gUnloop2Step_column_is_satisfiable
#print axioms cliffL2Step_evalF
#print axioms cliffU2Step_evalF
#print axioms gLoop2Step_and_gUnloop2Step_differ
#print axioms embed_is_cost_transparent
#print axioms gidneyModAddBack_R_count_parsed_holds
#print axioms gidneyModAddBack_column_is_satisfiable
#print axioms gidneyModAddBack_elab_cost
#print axioms gidneyAddNoCarry_elab_cost
#print axioms gConditionalAddPNC_elab_cost
#print axioms gAddConstNoCarry_elab_cost
#print axioms gPrepMaskedP_elab_cost
#print axioms gPrepConst_elab_cost
#print axioms cliffBack_evalF
#print axioms gPopCountBelow_app_value
#print axioms gPrepMasked_popcounts_differ
#print axioms gidneyModAddBack_unelaborated_call_refuses_to_price
#print axioms gGadgets_count
#print axioms gGradientPrep_R_count_parsed_holds
#print axioms gGradientPrep_column_is_satisfiable
#print axioms gRelease_elab_cost
#print axioms gidneyMeasInteriorRev_elab_cost
#print axioms gidneyForwardProp_elab_cost
#print axioms gidneyMeasReverse_elab_cost
#print axioms gidneyCompare_elab_cost
#print axioms gidneyCompare_R_count_parsed_holds
#print axioms gidneyCompare_column_is_satisfiable
#print axioms gidneyCompare_unelaborated_call_refuses_to_price
#print axioms cliffCmp_evalF
#print axioms gidneyCompare_measured_costs
#print axioms gidneyCompare_clifford_key_agrees
#print axioms gidneyCompare_four_of_five_keys_hold
#print axioms gradPrep_split_is_visible
#print axioms cxCascade_R_count_parsed_holds
#print axioms scatterBand_R_count_parsed_holds
#print axioms mxDescending_R_count_parsed_holds
#print axioms mzDescending_R_count_parsed_holds
#print axioms ventCorrectAt_R_count_parsed_holds
#print axioms cxCascade_column_is_satisfiable
#print axioms scatterBand_column_is_satisfiable
#print axioms mxDescending_column_is_satisfiable
#print axioms mzDescending_column_is_satisfiable
#print axioms ventCorrectAt_column_is_satisfiable
#print axioms cxCascade_unelaborated_call_refuses_to_price
#print axioms mxDescending_unelaborated_call_refuses_to_price
#print axioms mx_and_mz_do_not_cost_the_same

end FormalRV.Audit.Gidney2025.ResourceProof
