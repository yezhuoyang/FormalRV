import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Loop3.Loop3Step

/-!
# Gidney2025 resource proof: `gLoop3`

The column of `gLoop3`, the first nested loop, of shape `head ⨾ head ⨾ head ⨾ (for j) ⨾ tail`:
`Grover.cost_seq` composes the two loops with the straight-line statements, and the bounded loop
rule (`cost_forRange_sum_bdd`) is applied once per loop level, since `gLoop3Step` requires
`2 ≤ j`. `accYSwapG` and its cost; the parse pin; the three-level ledger (`l3InnerT`, `l3Trip`,
`l3Total`), with one spelling of the inner table offset; the circuit half (`gLoop3_elab_cost`); the
ledger reductions; the spec half (`toffL3_evalF`, `measL3_evalF`, `cliffL3_evalF`); the weld
(`gLoop3_R_count_parsed_holds`) and the controls.
-/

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

/-! ## §23 `gLoop3` — the seventeenth column, and the first nested loop

The spec pre-flight (`scripts/lean_checks/ProbeSpecPreflight.lean`) at
`--pin ell=16,W3b=8,w3=2` (the block's `pAt(i) ≤ 2^ell` forces `ell ≥ 16`,
`ell ≤ W3b·w3` then forces `W3b ≥ 8`) **agrees on all five keys at `W3a = 2, 3, 4`** —
toffoli `11 / 355 / 699`, clifford `114 / 4951 / 9788`, meas `28 / 533 / 1038`.  `W3a = 2` is the
degenerate point (both loops run zero trips); `W3a = 3` and `4` are the live ones, and they are what
makes this measurement worth anything.

The shape is `head ⨾ head ⨾ head ⨾ (for j) ⨾ tail`, which is why neither §15a's
`cost_call_forRange_sum_bdd` nor §17a's `cost_call_head_forRange_sum_bdd` fits: there is a tail as
well as a head.  **That is not a missing rule** — `Grover.cost_seq` composes the two `for`s with the
four straight-line statements directly, and §15a's bounded rule is applied twice, once per loop
level.  The bounded form is required at both levels: `gLoop3Step`'s own `requires` is `2 ≤ j`, so
a `∀ k` cell hypothesis is unsatisfiable at `j < 2` for exactly the reason §15b measures.

The outer loop runs `j = 2 … W3a−1`, so trip `u` is `j = 2 + u` on the circuit side while
`cliffL3`'s Σ index is `j` with the cube written `(j+2)·WB + k`.  `2 + u` and `u + 2` are the same
number and different terms; `l3InnerT` below fixes one spelling so the table argument is one atom on
both channels.  A `Σ` whose body's table offset differs by an association is a `cxTableN` atom
mismatch, not an arithmetic one, and `omega` cannot see through it.
-/

qparmspec_def gL3Req from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop3"

/-! ### §23a `accYSwapG` — three cascades, `3·bits` Cliffords -/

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
    simpa using! hbE
  · show (GExpr.lit (bE.eval eenv aenv)).eval _ aenv = bv
    simpa using! hbE
  · show (GExpr.lit (bE.eval eenv aenv)).eval _ aenv = bv
    simpa using! hbE
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, cxCascadeCost,
      Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §23b The parse pin

The four long slot expressions are `∃`-abstracted, and that is a correctness device, not
laziness.  `Circ.costN?` prices by constructor and never by slot, so the record-band arguments of
`gLoop3Step`, `mxDescending` and `mzDescending` cannot move any number below.  Writing them out
would put ~80 lines of hand-transcribed `GExpr` between the reader and the four arguments that do
matter — `2·w3`, `ell+1`, `modulus` and the table offset — and every one of those 80 lines is a
place a `rfl` pin can be wrong in a way that still builds.  The `∃` says exactly what is claimed:
the body has this shape for some slot expressions, and the price does not depend on which. -/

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

/-! ### §23c The three-level ledger -/

/-- the table offset of inner step `(u, v)`, spelled once.  Outer trip `u` is `j = u + 2`. -/
def l3InnerT (w3 W3b tv u v : Nat) : Nat :=
  tv + 2 ^ (2 * w3) + ((u + 2) * W3b + v) * 2 ^ (2 * w3)

def l3Inner (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u v : Nat) : Cost :=
  l3StepCost w3 e (l3InnerT w3 W3b tv u v) md tb

/-- outer trip `u`: `W3b` inner steps, one `accYSwapG(ell+1)` = `3·(ell+1)` Cliffords, and one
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

/-! ### §23d The circuit half

Five distinct fuels, computed from the parse.  The body is `A ⨾ (B ⨾ (C ⨾ (LOOP ⨾ D)))`, so
`A` sits at `F₀−1`, `B` at `F₀−2`, `C` at `F₀−3`, and `LOOP` and `D` share `F₀−4`.  The outer
`for` spends one more, its cell one, the inner `for` one, and `gLoop3Step` uses the proved fuel `45`
(§22) ⇒ `F₀ − 4 ≥ 48`, i.e. `F₀ = f + 52` and the call `f + 53`. -/

/-- Rail material — `elab_forRange` + §15a, for a `for` that is not the whole body of a call.
    It exists because `rw` is syntactic and `Circ.substE` is not.  `elab_call_idM` leaves the body
    as `Circ.substE σ (Circ.forRange …)`, which `rw [elab_forRange]` cannot see through even though
    the two are defeq; `refine` against this lemma can, because it unifies up to reduction.  No new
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

/-! **The arguments are literals here, and that is a deliberate narrowing.**  §21's `gLoop1`
column is stated at arbitrary argument `GExpr`s because `gLoop1` is called under a binder (from
`tailAfterPrimes` and from `gOnePrime`).  `gLoop3`'s own column is not: what a caller needs from it
is the ledger, and what this file needs from it is a welded column at a point its `requires`
admits.  Stating it at `.lit` arguments removes ~40 `x.eval eenv aenv = v` side conditions whose
only content is `rfl`.  The lemma that does get spent under a binder — `gLoop3Step_elab_cost`,
§22 — is fully general, and that is the one the two loop levels below apply. -/
set_option maxHeartbeats 1000000 in
theorem gLoop3_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv rcv cbv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb)) (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 53) eenv
        (Circ.call "gLoop3"
          [.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit rcv, .lit cbv] mm)).costN? 0 lenv aenv
      = some (l3Total w3v W3av W3bv e tv mdv tb) := by
  obtain ⟨d, hfind, hparams, rsE, csE, mxE, mzE, hbody⟩ := gLoop3_defines
  rw [show f + 53 = f + 52 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 52) eenv hfind
        [GExpr.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv,
         .lit abv, .lit pbv, .lit hbv, .lit tv, .lit rcv, .lit cbv] hm,
      hparams, hbody]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 48) _ _ _ _ _ MapExpr.idM rfl (2 * w3v) rfl)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gLookupPP_elab_cost eenv lenv (f + 34) _ _ _ _ _ _ _ _ MapExpr.idM rfl
        (2 * w3v) (e + 2) tv tb haenv rfl rfl rfl (by omega))
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (cxCascade_elab_cost eenv lenv (f + 46) _ _ _ _ _ MapExpr.idM rfl (2 * w3v) rfl)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (cost_forRange_sum_bdd eenv lenv (f + 47) _ _ _ _
            (l3Trip w3v e W3bv tv mdv tb) (W3av - 2) rfl ?_)
          (mzDescending_elab_cost eenv lenv (f + 42) _ _ _ _ MapExpr.idM rfl (e + 2) rfl))))) ?_
  · -- Outer trip `u`: `j = 2 + u`.  Inner loop, then `accYSwapG`, then `mxDescending`.
    intro u _
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cost_forRange_sum_bdd (("j", (2 : Nat) + u) :: eenv) lenv (f + 45) _ _ _ _
        (l3Inner w3v e W3bv tv mdv tb u) W3bv rfl ?_)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (accYSwapG_elab_cost (("j", (2 : Nat) + u) :: eenv) lenv (f + 39) _ _ _ _ _
          MapExpr.idM rfl (e + 2) rfl)
        (mxDescending_elab_cost (("j", (2 : Nat) + u) :: eenv) lenv (f + 38) _ _ _ _
          MapExpr.idM rfl (e + 2) rfl))) ?_
    · -- Inner trip `v`: the table offset is the only argument that moves.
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
      -- `"k" == "j"` does not reduce under `simp only` without being named.  The `.var "j"`
      -- lookup walks past the `"k"` binding, and the `List.find?` match stays stuck otherwise.
      have hkj : (("k" : String) == "j") = false := by decide
      simp only [nexpr_eval, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
        hkj, l3InnerT]
      ring
    · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, l3Trip, mxDescCost,
        Cost.mk.injEq]
      and_intros <;> first | omega | trivial
  -- `lookupPPCost` is in the simp set for the `rot` key and nothing else.  `omega` does not
  -- reduce a structure projection, so `(lookupPPCost …).rot` stays an opaque atom and the `rot`
  -- conjunct — `0 + (atom + (0 + (Σ + 0))) = Σ` — becomes unprovable.  Measured.
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, l3Total, cxCascadeCost,
      mzDescCost, lookupPPCost, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §23e The ledger reductions

Three of the five keys do not see the table at all, so their Σs collapse to products.  The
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

/-- The only key whose Σ survives.  `Finset.sum_add_distrib` splits the per-trip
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

/-! ### §23f The spec half -/

/-- Rail-shaped: `evalF_sum_nat` with the `List.sum` already converted to a `Finset.sum`. -/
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
  -- The double Σ, one level at a time.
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
      exact toN_natCast _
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
      · rw [evalF_var_any, hWB2]; exact toN_natCast _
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
          FormalRV.QParamSpec.BasisRail.valN_pow gDefs 62 c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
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

/-! ### §23g The seventeenth column, welded -/

theorem gLoop3_resource_is_the_parse :
    gL3Req.resource =
      [ (ResKey.toffoli, .app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.clifford,
          .app "cliffL3"
            [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "tOff"]) ] := rfl

/-- Five keys, all five `specCostOK`-constrained.  `2 ≤ W3a` is the block's own `requires` and
    is spent exactly where the ℕ-monus `WA − 2` appears — three times, once per line that mentions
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

/-- **`gLoop3`'s column holds** — `toffoli`, `t`, `clifford`, `rot`, `meas`, at a real
    table on both channels, over a nested loop.  `1 ≤ w3` is spent on the circuit half only
    (`lookupPP`'s `1 ≤ a`) and `2 ≤ W3a` on the spec half only (three `WA − 2` monuses). -/
theorem gLoop3_R_count_parsed_holds (dim w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv rcv cbv : Nat)
    (tb : Nat → Nat) (env : VarEnv) (off : Nat) (mm : MapExpr) (hm : mm.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hw : 1 ≤ w3v) (hWa : 2 ≤ W3av) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 53) env
        (Circ.call "gLoop3"
          [.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit rcv, .lit cbv] mm))
      gL3Req gDefs 64 (gCtxL3 dim w3v W3av W3bv (e + 1) mdv tv tb) :=
  Meaning.SpecCost.intro
    (gLoop3_elab_cost env env off mm hm w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv rcv cbv tb
      haenv hw)
    (gLoop3_R_count_parsed dim w3v W3av W3bv e tv mdv tb hWa)

/-- Anti-vacuity, **inside `gLoop3`'s own `requires`**, every conjunct checked numerically at
    `w3 = 2, W3a = 3, W3b = 8, ell = 16, modulus = 35597 = pAt(0), dlogBase = 0, resBase = 12,
    helpBase = 66, addrBase = 120, ppBase = 124, tOff = 0, recBase = 1024, cb = 0`, with
    `i = 0`, `D = 2`, `offL3c = 0`, `primeStride` any, `recTop = 2048`, `dim = 4096`:
      `2 ≤ W3a`                        → `2 ≤ 3`                    ✓
      `2 ≤ ell`                        → `2 ≤ 16`                   ✓
      `0 < w3`                         → `0 < 2`                    ✓
      `ell ≤ W3b·w3`                   → `16 ≤ 16`                  ✓
      `0 < W3b`                        → `0 < 8`                    ✓
      `modulus = pAt(i)`               → `35597 = pAt(0)`           ✓
      `pAt(i) ≤ 2^ell`                 → `35597 ≤ 65536`            ✓
      `tOff = i·primeStride + offL3c`  → `0 = 0·s + 0`              ✓ (at `i = 0`, any stride)
      `dlogBase + 3(D+2) ≤ resBase`    → `0 + 12 = 12 ≤ 12`         ✓
      `resBase + 3(ell+2) ≤ helpBase`  → `12 + 54 = 66 ≤ 66`        ✓
      `helpBase + 3(ell+2) ≤ addrBase` → `66 + 54 = 120 ≤ 120`      ✓
      `addrBase + 2·w3 ≤ ppBase`       → `120 + 4 = 124 ≤ 124`      ✓
      `ppBase + 2^(2w3) ≤ dim`         → `124 + 16 = 140 ≤ 4096`    ✓
      `cb + 2^(2w3) − 2w3 − 1 + (W3a−2)(W3b(2^(2w3) − 2w3 + 3ell) + ell + 1) + ell + 1 ≤ recTop`
                                       → `11 + 1·(8·60 + 17) + 17 = 525 ≤ 2048` ✓
      `recBase + (W3a−2)·W3b ≤ recTop` → `1024 + 8 = 1032 ≤ 2048`   ✓
      `recTop ≤ dim`                   → `2048 ≤ 4096`              ✓
    `ell ≥ 16` is forced, not chosen: `pAt(0) = 35597` and `pAt(i) ≤ 2^ell`.  A witness at a
    convenient `ell = 2` would be outside the block's own `requires` — the exact trap §14 records
    `gLoop2Step` falling into. -/
theorem gLoop3_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 53) []
        (Circ.call "gLoop3"
          [.lit 2, .lit 3, .lit 8, .lit 16, .lit 35597, .lit 0, .lit 12, .lit 120, .lit 124,
           .lit 66, .lit 0, .lit 1024, .lit 0] MapExpr.idM))
      gL3Req gDefs 64 (gCtxL3 4096 2 3 8 16 35597 0 (fun i => i)) :=
  gLoop3_R_count_parsed_holds 4096 2 3 8 15 35597 0 12 120 124 66 0 1024 0 (fun i => i) [] 0
    MapExpr.idM rfl rfl (by norm_num) (by norm_num)

/-- …and the ledger reproduces the pre-flight's numbers exactly.  At `w3 = 2, W3a = 3, W3b = 8,
    ell = 16` the harness measured `toffoli 355`, `t 2485`, `meas 533` on the elaborated call, by a
    completely independent ℚ-shadow implementation.  These three keys are table-blind (only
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

end FormalRV.Audit.Gidney2025.ResourceProof
