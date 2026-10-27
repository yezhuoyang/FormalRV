import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail.Unloop3Circuit

/-!
# Gidney2025 resource proof: `gUnloop3`, the spec half and the weld

The spec half of `gUnloop3`: its context (`gCtxU3`), the three `define`s, one a double `Σ` twice
over, and the three `U3` lines off the parse (`toffU3_evalF`, `measU3_evalF`,
`u3_double_sum_evalF`, `cliffU3_evalF`); the weld under the block's own `requires`
(`gUnloop3_R_count_parsed_holds`); and the controls (`gUnloop3_column_is_satisfiable`,
`gUnloop3_column_reads_Tanf_not_Tbar`, the `halfB` block invisible at period-8 tables and visible
at a coarse one).
-/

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

/-! ### §30g THE SPEC HALF — three `define`s, one of them a DOUBLE Σ TWICE OVER -/

qparmspec_def gU3Req from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop3"

theorem gUnloop3_resource_is_the_parse :
    gU3Req.resource =
      [ (ResKey.toffoli, .app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.t, .mul (.lit 7)
          (.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.clifford, .app "cliffU3"
          [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "tOff",
           .var "ventA", .var "ventC"]) ] := rfl

/-- EIGHT VARIABLES AND TWO ARRAY CHANNELS.  The eight are exactly the ones the three `U3`
    lines name.  `ventA` IS AMONG THEM AND IS DEAD — `cliffU3` takes it as a parameter and never
    uses it (`Gidney2025.prog:163-168`).  It is carried here anyway, because dropping it from
    the context would make this column's `resource` line stop being the PARSE. -/
noncomputable def gCtxU3 (dim w3 W3a W3b ell modulus tOff ventA ventC : Nat)
    (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", modulus),
       ("tOff", tOff), ("ventA", ventA), ("ventC", ventC)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxU3_vars (dim w3 W3a W3b ell md tOff vA vC : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3 dim w3 W3a W3b ell md tOff vA vC tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w3", ((w3 : ℕ) : ℂ)), ("W3a", ((W3a : ℕ) : ℂ))
      , ("W3b", ((W3b : ℕ) : ℂ)), ("ell", ((ell : ℕ) : ℂ)), ("modulus", ((md : ℕ) : ℂ))
      , ("tOff", ((tOff : ℕ) : ℂ)), ("ventA", ((vA : ℕ) : ℂ))
      , ("ventC", ((vC : ℕ) : ℂ)) ] := rfl

theorem gCtxU3_arrs (dim w3 W3a W3b ell md tOff vA vC : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxU3 dim w3 W3a W3b ell md tOff vA vC tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxU3 dim w3 W3a W3b ell md tOff vA vC tanf tbar).lookupArr "Tbar" j
      = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxU3]

theorem gToffU3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffU3") = some ("toffU3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.mul
            (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.lit 2)) (.var "WB"))
            (SExpr.app "toffU3Step" [.var "wW", .var "ellW"]))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasU3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measU3") = some ("measU3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.mul
              (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.lit 2)) (.var "WB"))
              (SExpr.app "measU3Step" [.var "wW", .var "ellW"]))
            (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- `cliffU3` TAKES EIGHT PARAMETERS AND USES SEVEN.  `vA` appears in the parameter list and
    NOWHERE in the body — that is the artifact's own recorded finding, not a transcription slip,
    and this `rfl` is what makes the claim checkable. -/
theorem gCliffU3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffU3") = some ("cliffU3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW", "md", "tOff", "vA", "vC"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
                    (SExpr.sum "k" (.var "WB")
                      (SExpr.app "cliffU3Step"
                        [.var "wW", .var "ellW", .var "md",
                         SExpr.add (.var "tOff")
                           (SExpr.mul
                             (SExpr.mul (.lit 2)
                               (SExpr.add
                                 (SExpr.mul (SExpr.add (.var "u") (.lit 2))
                                   (SExpr.mul (.lit 2) (.var "WB")))
                                 (.var "k")))
                             (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
                  (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
                    (SExpr.sum "k" (.var "WB")
                      (SExpr.app "cliffU3Step"
                        [.var "wW", .var "ellW", .var "md",
                         SExpr.add (.var "tOff")
                           (SExpr.mul
                             (SExpr.mul (.lit 2)
                               (SExpr.add
                                 (SExpr.add
                                   (SExpr.mul (SExpr.add (.var "u") (.lit 2))
                                     (SExpr.mul (.lit 2) (.var "WB")))
                                   (.var "WB"))
                                 (.var "k")))
                             (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))]))))
                (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.lit 4))
                  (SExpr.add (.var "ellW") (.lit 1))))
              (SExpr.mul (.lit 3) (SExpr.add (.var "ellW") (.lit 1))))
            (SExpr.mul (.lit 4) (.var "wW")))
          (SExpr.app "cliffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩


/-! ### §30h THE THREE `U3` LINES, OFF THE PARSE -/

set_option maxHeartbeats 1000000 in
theorem toffU3_evalF (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
        (.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU3_lookup
  set c0 : Ctx := gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "toffU3" "toffU3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWA : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWB : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hell : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  rw [evalF_add_nat gDefs 63 c1 _ _
      ((W3a - 2) * 2 * W3b
        * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1)))
      (toffVentN (2 * w3))
      (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2 * W3b)
        (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1))
        (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2) W3b
          (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) 2
            (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA])
              (evalF_lit_any _ _ _ _))
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hWB]))
        (toffU3Step_app_value 60 c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw])
          (by rw [evalF_var_any, hell])))
      (toffVent_app_value 61 c1 _ (2 * w3)
        (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw])))]
  rw [toffVentN_two_mul, u3Total_toff_eq]

set_option maxHeartbeats 1000000 in
theorem measU3_evalF (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
        (.app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasU3_lookup
  set c0 : Ctx := gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "measU3" "measU3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWA : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWB : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hell : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  rw [evalF_add_nat gDefs 63 c1 _ _
      ((W3a - 2) * 2 * W3b
         * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
       + 2 * (e + 1 + 1))
      (toffVentN (2 * w3))
      (evalF_add_nat gDefs 63 c1 _ _
        ((W3a - 2) * 2 * W3b
          * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1)))
        (2 * (e + 1 + 1))
        (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2 * W3b)
          (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
          (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2) W3b
            (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) 2
              (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA])
                (evalF_lit_any _ _ _ _))
              (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hWB]))
          (measU3Step_app_value 60 c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw])
            (by rw [evalF_var_any, hell])))
        (evalF_mul_nat gDefs 63 c1 _ _ 2 (e + 1 + 1) (evalF_lit_any _ _ _ _)
          (evalF_add_nat gDefs 63 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell])
            (evalF_lit_any _ _ _ _))))
      (toffVent_app_value 61 c1 _ (2 * w3)
        (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw])))]
  rw [toffVentN_two_mul, u3Total_meas_eq]

set_option maxHeartbeats 2000000 in
/-- **ONE WORKER FOR BOTH DOUBLE Σs.**  `cliffU3`'s two sums differ ONLY in the middle of the
    cube — `(u+2)*(2*WB)` for `HalfA`, `(u+2)*(2*WB) + WB` for `HalfB` — so the `u`-level and
    `k`-level plumbing is written once, and the difference enters as an `SExpr` `midE` together
    with its ℕ value `xtra`.

AN EARLIER VERSION PARAMETRISED THIS BY A `Bool` AND PUT AN `if` **INSIDE THE `SExpr`**.  It
does not work, and the way it fails is worth recording: `hsum false` leaves
`if false = true then … else …` UNREDUCED inside the `SExpr`, so the `rw` that consumes the result
fails with "did not find an occurrence of the pattern" and then PRINTS a pattern that looks
character-for-character like the goal.  An `SExpr` argument has to be an `SExpr`, not a decision
procedure over one. -/
theorem u3_double_sum_evalF (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat)
    (c1 : Ctx) (midE : SExpr) (xtra : Nat)
    (hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ))
    (hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ))
    (hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ))
    (hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ))
    (hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ))
    (ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hWa : 2 ≤ W3a)
    (hmid : ∀ u k : Nat,
      SExpr.evalF gDefs 62 ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)) midE
        = (((u + 2) * (2 * W3b) + xtra : ℕ) : ℂ)) :
    SExpr.evalF gDefs 63 c1
        (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
          (SExpr.sum "k" (.var "WB")
            (SExpr.app "cliffU3Step"
              [.var "wW", .var "ellW", .var "md",
               SExpr.add (.var "tOff")
                 (SExpr.mul (SExpr.mul (.lit 2) (SExpr.add midE (.var "k")))
                   (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
      = ((∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
            (u3StepCost w3 e md
              (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff : ℕ)
          : ℂ) := by
  refine evalF_sum_fin 63 c1 "u" _ _ (W3a - 2)
    (fun u => ∑ k ∈ Finset.range W3b,
      (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
        tanf tbar).cliff) ?_ ?_
  · rw [evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
      (evalF_lit_any _ _ _ _)]
    exact toN_of_natCast _
  · intro u _
    set c2 : Ctx := c1.withVar "u" ((u : ℕ) : ℂ) with hc2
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
    refine evalF_sum_fin 63 c2 "k" _ _ W3b
      (fun k => (u3StepCost w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff) ?_ ?_
    · rw [evalF_var_any, hWB2]; exact toN_of_natCast _
    · intro k _
      set c3 : Ctx := c2.withVar "k" ((k : ℕ) : ℂ) with hc3
      have hw3 : c3.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hw2]; simp [Ctx.lookupVar]
      have hell3 : c3.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hell2]; simp [Ctx.lookupVar]
      have hmd3 : c3.lookupVar "md" = ((md : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hmd2]; simp [Ctx.lookupVar]
      have ht3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← ht2]; simp [Ctx.lookupVar]
      have hk3 : c3.lookupVar "k" = ((k : ℕ) : ℂ) := by
        rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
      have hanf3 : ∀ j, c3.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := fun j => hanf1 j
      have hbar3 : ∀ j, c3.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := fun j => hbar1 j
      have hpow : SExpr.evalF gDefs 62 c3
          (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))
          = ((2 ^ (2 * w3) : ℕ) : ℂ) :=
        evalF_pow_nat gDefs 62 c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
          (evalF_mul_nat gDefs 62 c3 _ _ 2 w3 (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hw3]))
      exact cliffU3Step_app_value 58 c3 _ _ _ _ w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar hanf3 hbar3
        (by rw [evalF_var_any, hw3]) (by rw [evalF_var_any, hell3])
        (by rw [evalF_var_any, hmd3])
        (evalF_add_nat gDefs 62 c3 _ _ tv
          (2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
          (by rw [evalF_var_any, ht3])
          (evalF_mul_nat gDefs 62 c3 _ _
            (2 * ((u + 2) * (2 * W3b) + xtra + k)) (2 ^ (2 * w3))
            (evalF_mul_nat gDefs 62 c3 _ _ 2 ((u + 2) * (2 * W3b) + xtra + k)
              (evalF_lit_any _ _ _ _)
              (evalF_add_nat gDefs 62 c3 _ _ ((u + 2) * (2 * W3b) + xtra) k
                (hmid u k) (by rw [evalF_var_any, hk3])))
            hpow))

set_option maxHeartbeats 4000000 in
/-- **THE CLIFFORD LINE — TWO DOUBLE Σs, EACH OVER A DIFFERENT BLOCK OF CUBES.**

THE TWO Σs DIFFER ONLY BY `+ WB` INSIDE THE CUBE, and that is the entire content of the
`HalfA`/`HalfB` split.  If the `+ WB` were dropped, this lemma would still be TRUE on `toffoli`,
`t`, `rot` and `meas` — none of them reads the cube — and the column would price `HalfB` at
`HalfA`'s table rows.  §30j's table-not-blind control is what separates the two. -/
theorem cliffU3_evalF (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    SExpr.evalF gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
        (.app "cliffU3"
          [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "tOff",
           .var "ventA", .var "ventC"])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU3_lookup
  set c0 : Ctx := gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "cliffU3" "cliffU3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell",
         SExpr.var "modulus", SExpr.var "tOff", SExpr.var "ventA", SExpr.var "ventC"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW", "md", "tOff", "vA", "vC"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell",
          SExpr.var "modulus", SExpr.var "tOff", SExpr.var "ventA", SExpr.var "ventC"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by
    rw [hc1, hc0]; exact fun j => (gCtxU3_arrs dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar j).1
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
    rw [hc1, hc0]; exact fun j => (gCtxU3_arrs dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar j).2
  -- the two `midE`s, and their ℕ values.  `HalfA` is `xtra = 0`; `HalfB` is `xtra = W3b`.
  have hmidA : ∀ u k : Nat,
      SExpr.evalF gDefs 62 ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
        = (((u + 2) * (2 * W3b) + 0 : ℕ) : ℂ) := by
    intro u k
    have hu : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "u"
        = ((u : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    simpa using
      evalF_mul_nat gDefs 62 _ _ _ (u + 2) (2 * W3b)
        (evalF_add_nat gDefs 62 _ _ _ u 2 (by rw [evalF_var_any, hu]) (evalF_lit_any _ _ _ _))
        (evalF_mul_nat gDefs 62 _ _ _ 2 W3b (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hWB]))
  have hmidB : ∀ u k : Nat,
      SExpr.evalF gDefs 62 ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.add
            (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
            (.var "WB"))
        = (((u + 2) * (2 * W3b) + W3b : ℕ) : ℂ) := by
    intro u k
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    exact evalF_add_nat gDefs 62 _ _ _ ((u + 2) * (2 * W3b)) W3b
      (by simpa using hmidA u k) (by rw [evalF_var_any, hWB])
  have hSA := u3_double_sum_evalF w3 W3a W3b e md tv tanf tbar c1 _ 0
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidA
  have hSB := u3_double_sum_evalF w3 W3a W3b e md tv tanf tbar c1 _ W3b
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidB
  simp only [Nat.add_zero] at hSA
  have hvent : SExpr.evalF gDefs 63 c1
      (SExpr.app "cliffVent" [SExpr.mul (.lit 2) (.var "wW")])
      = ((cliffPPTotalN w3 + cliffPPTotalN w3 + 3 * (2 ^ w3 * 2 ^ w3) : ℕ) : ℂ) := by
    have hdiv : 2 * w3 / 2 = w3 := by omega
    have hsub2 : 2 * w3 - w3 = w3 := by omega
    simpa only [hdiv, hsub2] using
      cliffVent_app_value 59 c1 _ (2 * w3)
        (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1]))
  rw [evalF_add_nat gDefs 63 c1 _ _ _
      (cliffPPTotalN w3 + cliffPPTotalN w3 + 3 * (2 ^ w3 * 2 ^ w3))
      (evalF_add_nat gDefs 63 c1 _ _ _ (4 * w3)
        (evalF_add_nat gDefs 63 c1 _ _ _ (3 * (e + 1 + 1))
          (evalF_add_nat gDefs 63 c1 _ _ _ ((W3a - 2) * 4 * (e + 1 + 1))
            (evalF_add_nat gDefs 63 c1 _ _ _ _ hSA hSB)
            (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 4) (e + 1 + 1)
              (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) 4
                (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
                  (evalF_lit_any _ _ _ _))
                (evalF_lit_any _ _ _ _))
              (evalF_add_nat gDefs 63 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
                (evalF_lit_any _ _ _ _))))
          (evalF_mul_nat gDefs 63 c1 _ _ 3 (e + 1 + 1) (evalF_lit_any _ _ _ _)
            (evalF_add_nat gDefs 63 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
              (evalF_lit_any _ _ _ _))))
        (evalF_mul_nat gDefs 63 c1 _ _ 4 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1])))
      hvent]
  rw [u3Total_cliff_eq w3 W3a W3b e md tv vC tanf tbar hWa hWb]

/-! ### §30i **`gUnloop3` — THE TWENTY-SECOND COLUMN, WELDED** -/

/-- FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.

THE TWO HYPOTHESES ARE THE BLOCK'S OWN `requires`, CONJUNCTS 3 AND 4 (`2 ≤ W3a`, `0 < W3b`).
They are spent in exactly one place — `u3Total_cliff_eq`, inside the two reflections — and they
are what keeps the ℕ-monus loop indices from clamping.  Saying "no hypothesis" would be false;
saying they are the block's own is the honest form, and `gUnloop3_column_is_satisfiable` checks
both numerically along with the other eleven. -/
theorem gUnloop3_R_count_parsed (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    specCostOK gU3Req gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
      (u3Total w3 W3a W3b e md tv vC tanf tbar) := by
  intro key val hmem
  rw [gUnloop3_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff := toffU3_evalF dim w3 W3a W3b e md tv vA vC tanf tbar hWa
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff,
        u3Total_t_eq]
  · refine toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).rot) ?_
    rw [evalF_lit_any, u3Total_rot_eq]
  · exact toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).meas)
      (measU3_evalF dim w3 W3a W3b e md tv vA vC tanf tbar hWa)
  · exact toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).cliff)
      (cliffU3_evalF dim w3 W3a W3b e md tv vA vC tanf tbar hWa hWb)

/-- **`gUnloop3`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, against a REAL `Tanf` AND a REAL `Tbar`, with `W3a − 2` rounds of `2·W3b`
    steps each priced at their OWN table cubes.

FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits (`tbl:logical-costs`) and `Additions|Lookups|Phaseups|Toffolis`
(`tbl:subroutine-tallies`) — **no Clifford, T or measurement column exists in the paper** — so
those three keys say "the circuit agrees with our own `resource` line", never "the circuit agrees
with Gidney". -/
theorem gUnloop3_R_count_parsed_holds
    (dim w3 W3a W3b e md dbv rbv abv pbv hbv tv vC vA rcv cbv : Nat)
    (tanf tbar : Nat → Nat) (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hw : 1 ≤ w3) (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) (hf : 5 ≤ off) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 47) env
        (Circ.call "gUnloop3"
          [.lit w3, .lit W3a, .lit W3b, .lit (e + 1), .lit md, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit vC, .lit vA, .lit rcv, .lit cbv] mm))
      gU3Req gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar) :=
  Meaning.SpecCost.intro
    (gUnloop3_elab_cost env env off mm hm w3 W3a W3b e md dbv rbv abv pbv hbv tv vC vA rcv cbv
      tanf tbar hanf hbar hw hf)
    (gUnloop3_R_count_parsed dim w3 W3a W3b e md tv vA vC tanf tbar hWa hWb)


/-! ### §30j THE CONTROLS -/

/-- A concrete cost-column witness at the corrected minimum fuel 52. The source
semantic preconditions are separate from this `SpecCost` claim. -/
theorem gUnloop3_column_is_satisfiable :
    SpecCost [] [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (5 + 47) []
        (Circ.call "gUnloop3"
          [.lit 2, .lit 3, .lit 2, .lit 2, .lit 3, .lit 0, .lit 12288, .lit 28672, .lit 32768,
           .lit 20480, .lit 4096, .lit 2, .lit 2, .lit 16384, .lit 8192] MapExpr.idM))
      gU3Req gDefs 64
      (gCtxU3 131072 2 3 2 2 3 4096 2 2
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gUnloop3_R_count_parsed_holds 131072 2 3 2 1 3 0 12288 28672 32768 20480 4096 2 2 16384 8192
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) [] 5
    [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
    MapExpr.idM rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by omega)

/-- **THE FOUR TABLE-FREE KEYS EQUAL THE PRE-FLIGHT'S OWN MEASUREMENT, AT *ARBITRARY*
    TABLES, AT *TWO* WIDTHS.**

`ProbeSpecPreflight` walks the ELABORATED circuit in ℚ, in another program, by another method.
It reported `toffoli 126 · t 882 · meas 164 · rot 0` at `W3a = 3` and
`toffoli 250 · t 1750 · meas 320 · rot 0` at `W3a = 4`.  `u3Total` — built here out of
`Finset.sum`s over `gUnloop3Step` — gives the same eight numbers, and the `∀ tanf tbar` says the
agreement cannot be an artefact of a lucky table.

THE TWO WIDTHS ARE NOT DECORATION.  `W3a = 3` runs ONE round and `W3a = 4` runs TWO, so the
difference `250 − 126 = 124` is exactly one round's `2·W3b = 4` steps at `31` Toffolis each.  A
ledger that had the trip count wrong — the single most likely way to get a reflected loop wrong —
would match at one width and not at two. -/
theorem gUnloop3_witness_table_free_keys (tanf tbar : Nat → Nat) :
    (u3Total 2 3 2 1 3 4096 2 tanf tbar).toff = 126
  ∧ (u3Total 2 3 2 1 3 4096 2 tanf tbar).t = 882
  ∧ (u3Total 2 3 2 1 3 4096 2 tanf tbar).meas = 164
  ∧ (u3Total 2 3 2 1 3 4096 2 tanf tbar).rot = 0
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).toff = 250
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).t = 1750
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).meas = 320
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).rot = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [u3Total_toff_eq, u3Total_t_eq, u3Total_meas_eq, u3Total_rot_eq]
      try decide

/-- **`Tanf` IS LOAD-BEARING; `Tbar` IS NOT (2026-10-09).**  Zeroing `Tanf` drops `clifford` by
    **192** (the `cxTable` terms inside the steps' eight `lookupPP`s).  Zeroing `Tbar` changes
    nothing: the four steps' eight phaseups and the tail's one are record-parity grids, `3·16`
    Cliffords each whatever the table.  (The per-bit vent bands they replaced priced `513` at these
    tables; the grids price `432`.)

The two corners are 1,763 and 1,571: the strict-comparison totals 1,844 and 1,652 less `513`, plus
`432`. -/
theorem gUnloop3_column_reads_Tanf_not_Tbar :
    (u3Total 2 3 2 1 3 4096 2 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 1763
  ∧ (u3Total 2 3 2 1 3 4096 2 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 1763
  ∧ (u3Total 2 3 2 1 3 4096 2 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 1571
  ∧ (u3Total 2 3 2 1 3 4096 2 (fun _ => 0) (fun _ => 0)).cliff = 1571 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [u3Total, sumCost, u3Round, u3TripA, u3TripB, u3CubeA, u3CubeB, u3StepCost,
        lookupPPCost, cxTableN, cliffPPTotalN, ppCost, ppRelCost]
      decide

/-- **A RETRACTION, AND THE FINDING THAT REPLACED IT.**

I wrote this control as a `≠` — "summing `HalfB` over `HalfA`'s block of cubes gives a DIFFERENT
clifford total, so the `+ WB` is load-bearing numerically" — and **`decide` proved it FALSE.**  The
two blocks give the SAME total, and the cause is not the ledger:

  * `ProbeSpecPreflight.arrFn` is `fun j => (7*j + 3 + 5*k) % 8` — **PERIODIC WITH PERIOD 8**;
  * every table window this column sums is `2^(2*w3) = 16` consecutive rows — **TWO WHOLE PERIODS**;
  * and any two windows of `16` consecutive rows of a period-`8` function have equal sums.

**SO THE `+ WB` IS INVISIBLE TO THE PRE-FLIGHT'S OWN DEFAULT TABLES.**  That does not make the
column wrong — `u3_double_reflect_B` carries the `+ WB` symbolically and `cliffU3_evalF` does not
close without it — but it does mean the pre-flight's `AGREES` and
`gUnloop3_column_reads_Tanf_not_Tbar` above are **not evidence** for that part of the cube.  A
`HalfB` mis-summed over `HalfA`'s block would have passed both.  Recorded as an equality, with the
cause named, rather than deleted. -/
theorem gUnloop3_halfB_block_is_invisible_at_period_8_tables :
    (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
       (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + k) * 2 ^ (2 * 2))
         (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff)
    = (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
         (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + 2 + k) * 2 ^ (2 * 2))
           (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff) := by
  simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN]
  decide

/-- **AND HERE IS A TABLE THAT DOES SEE IT.**  `fun j => (j / 64) % 8` is constant on each
    block of 64 consecutive rows, so the two windows — one based at `4352`, one at `4416`, which
    are `64` apart — read DIFFERENT constants.  The two blocks then price differently, which is
    what says the ledger really does distinguish `HalfA`'s cubes from `HalfB`'s.

THIS IS THE CONTROL THE PERIOD-8 TABLE COULD NOT BE.  It is also a standing note about the
pre-flight: a `resource` line that reads the wrong cube WITHIN a `2^(2*w3)`-aligned window cannot
be caught by `--zerotables` either, because zeroing a table removes both windows at once. -/
theorem gUnloop3_halfB_block_is_visible_at_a_coarse_table :
    (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
       (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + k) * 2 ^ (2 * 2))
         (fun j => (j / 64) % 8) (fun j => (7 * j + 8) % 8)).cliff)
    ≠ (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
         (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + 2 + k) * 2 ^ (2 * 2))
           (fun j => (j / 64) % 8) (fun j => (7 * j + 8) % 8)).cliff) := by
  simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN]
  decide

theorem gUnloop3_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gUnloop3"
        [.lit 2, .lit 3, .lit 2, .lit 2, .lit 3, .lit 0, .lit 12288, .lit 28672, .lit 32768,
         .lit 20480, .lit 4096, .lit 2, .lit 2, .lit 16384, .lit 8192] MapExpr.idM) = none :=
  rfl

#print axioms gUnloop3HalfA_defines
#print axioms gUnloop3HalfB_defines
#print axioms gUnloop3Round_defines
#print axioms gUnloop3Rounds_defines
#print axioms gUnloop3_defines
#print axioms u3_reflect_inner
#print axioms u3_reflect_outer
#print axioms u3_double_reflect_A
#print axioms u3_double_reflect_B
#print axioms cost_mx_band
#print axioms gUnloop3HalfA_elab_cost
#print axioms gUnloop3HalfB_elab_cost
#print axioms gUnloop3Round_elab_cost
#print axioms gUnloop3Rounds_elab_cost
#print axioms gUnloop3_elab_cost
#print axioms u3Total_toff_eq
#print axioms u3Total_meas_eq
#print axioms u3Total_t_eq
#print axioms u3Total_rot_eq
#print axioms u3Total_cliff_eq
#print axioms gUnloop3_resource_is_the_parse
#print axioms gToffU3_lookup
#print axioms gMeasU3_lookup
#print axioms gCliffU3_lookup
#print axioms toffU3_evalF
#print axioms measU3_evalF
#print axioms cliffU3_evalF
#print axioms gUnloop3_R_count_parsed
#print axioms gUnloop3_R_count_parsed_holds
#print axioms gUnloop3_column_is_satisfiable
#print axioms gUnloop3_witness_table_free_keys
#print axioms gUnloop3_column_reads_Tanf_not_Tbar
#print axioms gUnloop3_halfB_block_is_invisible_at_period_8_tables
#print axioms gUnloop3_halfB_block_is_visible_at_a_coarse_table
#print axioms gUnloop3_unelaborated_call_refuses_to_price

end FormalRV.Audit.Gidney2025.ResourceProof
