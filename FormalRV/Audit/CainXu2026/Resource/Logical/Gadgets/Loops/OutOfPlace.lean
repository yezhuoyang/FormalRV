import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Loops.CarryTree

/-!
# CainXu2026 resource proof: Draper's out-of-place adder

The columns of `qclaCompute`, `qclaComputeInv`, `qclaOutOfPlace` and `qclaOutOfPlaceStd`. Each is a
sequence of calls already priced (`qclaInitG`, `qclaInitP`, `qclaSumOut`, the carry tree), so the
circuit half is `Grover.cost_seq`; the spec half shows the closed forms `oopToff` and `oopCliffD`
equal to what the circuit counts (`oopToff_value`, from the additive round identities, and
`oopCliffD_value`, which needs `1 ≤ n`), with anti-vacuity checks and controls.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- `Binding` carries `ctxOf`; without it `cxCtx` would elaborate to an auto-bound implicit and
-- the theorems would be about nothing, which is why `autoImplicit` is off.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)

open FormalRV.QParamSpec.BasisRail (binWeight wgt_eq_binWeight log_eq_of_pow_le
  draperPSum draperGSum draperCSum toN_cast)

/-! ## §16 **DRAPER'S OUT-OF-PLACE ADDER — FOUR MORE COLUMNS ON TOP OF THE CARRY TREE**

`qclaCompute`, `qclaComputeInv`, `qclaOutOfPlace`, `qclaOutOfPlaceStd`.  EVERY ONE IS A `⨾` OF
CALLS whose pieces are already priced — §6's `qclaInitG` / `qclaInitP`, §7's `qclaSumOut`, §15's
`qclaCarry` / `qclaCarryInv` — so the circuit half is `Grover.cost_seq` and nothing else.  What is
new is the SPEC half: two more `define`s (`oopToff`, `oopCliffD`) whose closed forms have to be
shown equal to what the circuit counts.

**`oopToff` IS THE FIRST LINE WHERE THE PAPER'S ALGEBRA AND THE CIRCUIT'S ALGEBRA ARE
DIFFERENT EXPRESSIONS OF THE SAME NUMBER.**  Draper writes `5n − 3w(n) − 3⌊log n⌋ − 1`
(`oop-qcla-sec`, `log-adder.tex:521-523`); the circuit computes `n` init-G Toffolis plus
`2·P + G + C`.  `oopToff_value` closes the gap with §15b's three ADDITIVE round identities and one
`omega` — no ML monus anywhere, which is the whole reason those identities are stated additively.

**THE CLIFFORD COLUMNS NEED `1 ≤ n`, AND SAYING SO IS NOT BOOKKEEPING.**  The parsed lines are
`n − 1` and `3n − 1`, read through `evalF` into ℂ where subtraction is total; the circuit's counts
are `(n−1) + n + 1 + (n−1)` under ℕ monus.  The two agree only above zero, and the hypothesis is
carried explicitly rather than hidden — `qclaOutOfPlace`'s own `requires 1 < n` supplies it.

✅ AND THE `3n` / `3n − 1` DIVERGENCE A PREVIOUS LANE FLAGGED IS GONE, because THE CIRCUIT MOVED:
both `qclaInitP` calls now run `1 ≤ i < n` (`qclaInitP(n − 1, qa + st, …)`) and Draper's own
*"Set Z[0] ⊕= A[0]"* (`log-adder.tex:509`) is the single `CX(qa, qz)` in the body.  The line was
never relaxed; `oopCliffD` still reads `3n − 1` and the column now MEETS it. -/

/-! ### §16a THE `*_defines` PINS -/

theorem qclaCompute_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCompute" = some d
      ∧ d.params = ["n", "lg", "qa", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq
            (Circ.call "qclaInitG" [GExpr.var "n", GExpr.var "qa", GExpr.var "qb", GExpr.var "st",
              GExpr.var "qz"] (MapExpr.gen (GExpr.var "#i")))
            (Circ.seq
              (Circ.call "qclaInitP" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                GExpr.add (GExpr.var "qa") (GExpr.var "st"),
                GExpr.add (GExpr.var "qb") (GExpr.var "st"), GExpr.var "st"]
                (MapExpr.gen (GExpr.var "#i")))
              (Circ.call "qclaCarry" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb",
                GExpr.var "st", GExpr.var "qz", GExpr.var "qx"]
                (MapExpr.gen (GExpr.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaComputeInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaComputeInv" = some d
      ∧ d.params = ["n", "lg", "qa", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq
            (Circ.call "qclaCarryInv" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb",
              GExpr.var "st", GExpr.var "qz", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i")))
            (Circ.seq
              (Circ.call "qclaInitP" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                GExpr.add (GExpr.var "qa") (GExpr.var "st"),
                GExpr.add (GExpr.var "qb") (GExpr.var "st"), GExpr.var "st"]
                (MapExpr.gen (GExpr.var "#i")))
              (Circ.call "qclaInitG" [GExpr.var "n", GExpr.var "qa", GExpr.var "qb",
                GExpr.var "st", GExpr.var "qz"] (MapExpr.gen (GExpr.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaOutOfPlace_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaOutOfPlace" = some d
      ∧ d.params = ["n", "lg", "qa", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq
            (Circ.call "qclaCompute" [GExpr.var "n", GExpr.var "lg", GExpr.var "qa",
              GExpr.var "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx"]
              (MapExpr.gen (GExpr.var "#i")))
            (Circ.seq
              (Circ.call "qclaSumOut" [GExpr.var "n", GExpr.var "qb", GExpr.var "st",
                GExpr.var "qz"] (MapExpr.gen (GExpr.var "#i")))
              (Circ.seq (Circ.CX (GExpr.var "qa") (GExpr.var "qz"))
                (Circ.call "qclaInitP" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                  GExpr.add (GExpr.var "qa") (GExpr.var "st"),
                  GExpr.add (GExpr.var "qb") (GExpr.var "st"), GExpr.var "st"]
                  (MapExpr.gen (GExpr.var "#i"))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaOutOfPlaceStd_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaOutOfPlaceStd" = some d
      ∧ d.params = ["n", "lg"]
      ∧ d.body =
          Circ.call "qclaOutOfPlace" [GExpr.var "n", GExpr.var "lg", GExpr.lit 0, GExpr.var "n",
            GExpr.lit 1, GExpr.mul (GExpr.lit 2) (GExpr.var "n"),
            GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) (GExpr.lit 1)]
            (MapExpr.gen (GExpr.var "#i")) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §16b THE COST WITNESSES -/

/-- Draper's out-of-place steps 1–3: `n` init-G Toffolis plus the carry tree, and `n − 1`
    init-P CNOTs.  `n − 1`, not `n`: step 2 runs `1 ≤ i < n` (`log-adder.tex:503-505`). -/
def computeCost (n lg : Nat) : Cost :=
  { t := 7 * n + 7 * carryToffN n lg, toff := n + carryToffN n lg, cliff := n - 1 }

/-- …plus step 4 (`qclaSumOut`, `n` CNOTs), step 5 (`CX(qa, qz)`, ONE) and step 6 (init-P again,
    `n − 1`): `3n − 1` Cliffords, which is Draper's `oop-qcla-sec` count exactly. -/
def oopCost (n lg : Nat) : Cost :=
  { t := 7 * n + 7 * carryToffN n lg, toff := n + carryToffN n lg, cliff := 3 * n - 1 }

/-! ### §16c THE PRICING LEMMAS -/

/-- A `CX` prices the same at every fuel, zero included — the `CCX` remark of §15c, at the
    Clifford leaf `qclaOutOfPlace` step 5 spends. -/
theorem cx_cost_any {aenv : ArrEnv} (lenv eenv : VarEnv) (F : Nat) (a b : GExpr) :
    (elabAt cxGadgets aenv F eenv (Circ.CX a b)).costN? 0 lenv aenv = some { cliff := 1 } := by
  cases F with
  | zero => rfl
  | succ p => rw [FormalRV.QParam.elab_CX]; rfl

theorem qclaCompute_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 13) eenv
        (Circ.call "qclaCompute" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (computeCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCompute_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qaE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaInitG"
            [.lit (nE.eval eenv aenv), .lit (qaE.eval eenv aenv), .lit (qbE.eval eenv aenv),
             .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaInitP"
              [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1),
               GExpr.add (.lit (qaE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
               GExpr.add (.lit (qbE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
               .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
            (Circ.call "qclaCarry"
              [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
               .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 12 + 1) eenv
    (Circ.call "qclaCompute" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 12) eenv hfind
        [nE, lgE, qaE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaInitG_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv hnE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [nexpr_eval, hnE]))
      (qclaCarry_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE))) ?_
  simp only [Option.some_inj, computeCost, initGCost, initPCost, carryCost, toffCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem qclaComputeInv_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 13) eenv
        (Circ.call "qclaComputeInv" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (computeCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaComputeInv_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qaE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaCarryInv"
            [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
             .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaInitP"
              [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1),
               GExpr.add (.lit (qaE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
               GExpr.add (.lit (qbE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
               .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
            (Circ.call "qclaInitG"
              [.lit (nE.eval eenv aenv), .lit (qaE.eval eenv aenv), .lit (qbE.eval eenv aenv),
               .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 12 + 1) eenv
    (Circ.call "qclaComputeInv" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 12) eenv hfind
        [nE, lgE, qaE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaCarryInv_elab_cost (aenv := aenv) eenv lenv (f + 1) _ _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [nexpr_eval, hnE]))
      (qclaInitG_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv hnE))) ?_
  simp only [Option.some_inj, computeCost, initGCost, initPCost, carryCost, toffCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem qclaOutOfPlace_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 1 ≤ nv) :
    (elabAt cxGadgets aenv (f + 15) eenv
        (Circ.call "qclaOutOfPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (oopCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaOutOfPlace_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qaE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaCompute"
            [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qaE.eval eenv aenv),
             .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv),
             .lit (qxE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaSumOut"
              [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
               .lit (qzE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
            (Circ.seq (Circ.CX (.lit (qaE.eval eenv aenv)) (.lit (qzE.eval eenv aenv)))
              (Circ.call "qclaInitP"
                [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1),
                 GExpr.add (.lit (qaE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
                 GExpr.add (.lit (qbE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
                 .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i"))))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 14 + 1) eenv
    (Circ.call "qclaOutOfPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 14) eenv hfind
        [nE, lgE, qaE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 14 = f + 13 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 13 = f + 12 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaCompute_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaSumOut_elab_cost (aenv := aenv) eenv lenv (f + 9) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv hnE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (cx_cost_any lenv eenv (f + 11) _ _)
        (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _
          (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [nexpr_eval, hnE]))))) ?_
  simp only [Option.some_inj, oopCost, computeCost, sumOutCost, initPCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem qclaOutOfPlaceStd_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 1 ≤ nv) :
    (elabAt cxGadgets aenv (f + 16) eenv
        (Circ.call "qclaOutOfPlaceStd" [nE, lgE] m)).costN? 0 lenv aenv
      = some (oopCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaOutOfPlaceStd_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.call "qclaOutOfPlace"
          [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit 0,
           .lit (nE.eval eenv aenv), .lit 1,
           GExpr.mul (.lit 2) (.lit (nE.eval eenv aenv)),
           GExpr.add (GExpr.mul (.lit 3) (.lit (nE.eval eenv aenv))) (.lit 1)]
          (MapExpr.gen (.var "#i")) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 15 + 1) eenv
    (Circ.call "qclaOutOfPlaceStd" [nE, lgE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 15) eenv hfind [nE, lgE] hm, hsub]
  exact qclaOutOfPlace_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
    (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE hn

/-! ### §16d THE `define` VALUES FOR THE OUT-OF-PLACE LINE -/

theorem oopToff_lookup :
    cxDefs.find? (fun p => p.1 == "oopToff")
      = some ("oopToff", ⟨["n", "lg"], [],
          SExpr.sub (SExpr.sub (SExpr.sub (SExpr.mul (.lit 5) (.var "n"))
                                          (SExpr.mul (.lit 3) (SExpr.app "wgt" [.var "n"])))
                               (SExpr.mul (.lit 3) (SExpr.ilog2 (.var "n"))))
                    (.lit 1)⟩) := rfl

theorem oopCliffD_lookup :
    cxDefs.find? (fun p => p.1 == "oopCliffD")
      = some ("oopCliffD", ⟨["n"], [],
          SExpr.sub (SExpr.mul (.lit 3) (.var "n")) (.lit 1)⟩) := rfl

private theorem look_n2' (c : Ctx) (v w : ℂ) :
    ({ c with vars := ("n", v) :: ("lg", w) :: c.vars } : Ctx).lookupVar "n" = v := by
  simp [Ctx.lookupVar]

/-- **`oopToff(n, lg)` READS AS `n + carryToff(n, lg)`.**  Draper's `5n − 3w(n) − 3⌊log n⌋
    − 1` (`oop-qcla-sec`, `log-adder.tex:521-523`) and the circuit's `n` init-G Toffolis plus its
    carry tree are the SAME NUMBER — and that they are is exactly §15b's three additive round
    identities plus `omega`, with no ℕ monus anywhere. -/
theorem oopToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "oopToff" [.var "n", .var "lg"])
      = ((nv + carryToffN nv lgv : ℕ) : ℂ) := by
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app2_unfold "oopToff" "n" "lg" _ oopToff_lookup (F + 4) c (.var "n") (.var "lg")]
  simp only [evalF_var_any, hn, hlg]
  rw [show F + 4 = (F + 1) + 3 from rfl]
  simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_ilog2_any, evalF_var_any,
    look_n2', wgt_value (F + 1) _ nv (look_n2' c _ _), toN_cast,
    log_eq_of_pow_le nv lgv hlo hhi]
  have hp := pRounds_add nv lgv hlo hhi
  have hg := gRounds_add nv lgv hlo hhi
  have hc := cRounds_add nv lgv hlo hhi
  have key : (nv + carryToffN nv lgv) + 3 * binWeight nv + 3 * lgv + 1 = 5 * nv := by
    simp only [carryToffN]; omega
  have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) key
  push_cast at h2 ⊢
  first | linear_combination -h2 | linear_combination h2

/-- **`oopCliffD(n) = 3n − 1` READS AS THE CIRCUIT'S OWN CLIFFORD COUNT.**  Needs `1 ≤ n`:
    the ℂ-valued line is `3n − 1` outright while the circuit's is `(n−1) + n + 1 + (n−1)` under ℕ
    monus, and the two agree only above zero.  The gadget's `requires 1 < n` supplies it. -/
theorem oopCliffD_value (F : Nat) (c : Ctx) (nv : Nat) (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ))
    (hpos : 1 ≤ nv) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "oopCliffD" [.var "n"])
      = ((3 * nv - 1 : ℕ) : ℂ) := by
  have hl : ∀ v : ℂ, ({ c with vars := ("n", v) :: c.vars } : Ctx).lookupVar "n" = v := by
    intro v; simp [Ctx.lookupVar]
  rw [evalF_app1_unfold "oopCliffD" "n" _ oopCliffD_lookup F c (.var "n")]
  simp only [evalF_var_any, hn, evalF_sub_any, evalF_mul_any, evalF_lit_any, hl]
  have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) (show (3 * nv - 1) + 1 = 3 * nv by omega)
  push_cast at h2 ⊢
  first | linear_combination -h2 | linear_combination h2

/-! ### §16e THE SPEC HALVES -/

theorem qclaCompute_resource_is_the_parse :
    cxComputeReq.resource =
      [ (ResKey.toffoli, .add (.var "n") (.app "carryToff" [.var "n", .var "lg"]))
      , (ResKey.t, .mul (.lit 7) (.add (.var "n") (.app "carryToff" [.var "n", .var "lg"])))
      , (ResKey.clifford, .sub (.var "n") (.lit 1))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .sub (.add (.add (.var "n") (.app "carryToff" [.var "n", .var "lg"]))
          (.var "n")) (.lit 1)) ] := rfl

theorem qclaComputeInv_resource_is_the_parse :
    cxComputeInvReq.resource =
      [ (ResKey.toffoli, .add (.var "n") (.app "carryToff" [.var "n", .var "lg"]))
      , (ResKey.t, .mul (.lit 7) (.add (.var "n") (.app "carryToff" [.var "n", .var "lg"])))
      , (ResKey.clifford, .sub (.var "n") (.lit 1))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .sub (.add (.add (.var "n") (.app "carryToff" [.var "n", .var "lg"]))
          (.var "n")) (.lit 1)) ] := rfl

theorem qclaOutOfPlace_resource_is_the_parse :
    cxOutOfPlaceReq.resource =
      [ (ResKey.toffoli, .app "oopToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "oopToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "oopCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "oopToff" [.var "n", .var "lg"])
          (.app "oopCliffD" [.var "n"])) ] := rfl

theorem qclaOutOfPlaceStd_resource_is_the_parse :
    cxOutOfPlaceStdReq.resource =
      [ (ResKey.toffoli, .app "oopToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "oopToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "oopCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "oopToff" [.var "n", .var "lg"])
          (.app "oopCliffD" [.var "n"])) ] := rfl

/-- `n − 1` at the block's own fuel, and it is `((n − 1 : ℕ) : ℂ)` only because `1 ≤ n`. -/
theorem n_sub_one_at_ctx (dim n lg : Nat) (hpos : 1 ≤ n) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.sub (.var "n") (.lit 1))
      = ((n - 1 : ℕ) : ℂ) := by
  rw [evalF_sub_any, evalF_var_any, evalF_lit_any, look_nNL]
  have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) (show (n - 1) + 1 = n by omega)
  push_cast at h2 ⊢
  first | linear_combination -h2 | linear_combination h2

theorem oopToff_at_ctx (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "oopToff" [.var "n", .var "lg"])
      = ((n + carryToffN n lg : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 59 + 5 from rfl]
  exact oopToff_value 59 (cxCtxNL dim n lg) n lg (look_nNL dim n lg) (look_lgNL dim n lg) hlo hhi

theorem oopCliffD_at_ctx (dim n lg : Nat) (hpos : 1 ≤ n) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "oopCliffD" [.var "n"])
      = ((3 * n - 1 : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl]
  exact oopCliffD_value 63 (cxCtxNL dim n lg) n (look_nNL dim n lg) hpos

theorem qclaCompute_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hpos : 1 ≤ n) :
    specCostOK cxComputeReq cxDefs 64 (cxCtxNL dim n lg) (computeCost n lg) := by
  intro key val hmem
  rw [qclaCompute_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := n + carryToffN n lg) ?_
    rw [evalF_add_any, evalF_var_any, look_nNL, carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · refine toI_of_natCast_eq (m := 7 * n + 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, evalF_add_any, evalF_var_any, look_nNL,
        carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := n - 1) (n_sub_one_at_ctx dim n lg hpos)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

theorem qclaComputeInv_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hpos : 1 ≤ n) :
    specCostOK cxComputeInvReq cxDefs 64 (cxCtxNL dim n lg) (computeCost n lg) := by
  intro key val hmem
  rw [qclaComputeInv_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := n + carryToffN n lg) ?_
    rw [evalF_add_any, evalF_var_any, look_nNL, carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · refine toI_of_natCast_eq (m := 7 * n + 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, evalF_add_any, evalF_var_any, look_nNL,
        carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := n - 1) (n_sub_one_at_ctx dim n lg hpos)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

theorem qclaOutOfPlace_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hpos : 1 ≤ n) :
    specCostOK cxOutOfPlaceReq cxDefs 64 (cxCtxNL dim n lg) (oopCost n lg) := by
  intro key val hmem
  rw [qclaOutOfPlace_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := n + carryToffN n lg) (oopToff_at_ctx dim n lg hlo hhi)
  · refine toI_of_natCast_eq (m := 7 * n + 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, oopToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 3 * n - 1) (oopCliffD_at_ctx dim n lg hpos)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

theorem qclaOutOfPlaceStd_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n)
    (hhi : n < 2 * 2 ^ lg) (hpos : 1 ≤ n) :
    specCostOK cxOutOfPlaceStdReq cxDefs 64 (cxCtxNL dim n lg) (oopCost n lg) := by
  intro key val hmem
  rw [qclaOutOfPlaceStd_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := n + carryToffN n lg) (oopToff_at_ctx dim n lg hlo hhi)
  · refine toI_of_natCast_eq (m := 7 * n + 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, oopToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 3 * n - 1) (oopCliffD_at_ctx dim n lg hpos)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

/-! ### §16f THE COLUMNS, WELDED -/

theorem qclaCompute_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) (hpos : 1 ≤ n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 13) env
        (Circ.call "qclaCompute" [nE, lgE, qaE, qbE, stE, qzE, qxE] m))
      cxComputeReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaCompute_elab_cost env env off nE lgE qaE qbE stE qzE qxE m hm n lg hnE hlgE)
    (qclaCompute_R_count_parsed dim n lg hlo hhi hpos)

theorem qclaComputeInv_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) (hpos : 1 ≤ n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 13) env
        (Circ.call "qclaComputeInv" [nE, lgE, qaE, qbE, stE, qzE, qxE] m))
      cxComputeInvReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaComputeInv_elab_cost env env off nE lgE qaE qbE stE qzE qxE m hm n lg hnE hlgE)
    (qclaComputeInv_R_count_parsed dim n lg hlo hhi hpos)

theorem qclaOutOfPlace_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) (hpos : 1 ≤ n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 15) env
        (Circ.call "qclaOutOfPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m))
      cxOutOfPlaceReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaOutOfPlace_elab_cost env env off nE lgE qaE qbE stE qzE qxE m hm n lg hnE hlgE hpos)
    (qclaOutOfPlace_R_count_parsed dim n lg hlo hhi hpos)

theorem qclaOutOfPlaceStd_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) (hpos : 1 ≤ n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 16) env (Circ.call "qclaOutOfPlaceStd" [nE, lgE] m))
      cxOutOfPlaceStdReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaOutOfPlaceStd_elab_cost env env off nE lgE m hm n lg hnE hlgE hpos)
    (qclaOutOfPlaceStd_R_count_parsed dim n lg hlo hhi hpos)

/-! ### §16g ANTI-VACUITY AND THE CONTROLS -/

theorem qclaCompute_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 13) [("n", 5), ("lg", 2)]
        (Circ.call "qclaCompute"
          [.var "n", .var "lg", .lit 30, .lit 0, .lit 1, .lit 8, .lit 20] MapExpr.idM))
      cxComputeReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaCompute_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") (.lit 30) (.lit 0) (.lit 1) (.lit 8) (.lit 20) MapExpr.idM rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)

theorem qclaOutOfPlace_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 15) [("n", 5), ("lg", 2)]
        (Circ.call "qclaOutOfPlace"
          [.var "n", .var "lg", .lit 30, .lit 0, .lit 1, .lit 8, .lit 20] MapExpr.idM))
      cxOutOfPlaceReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaOutOfPlace_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") (.lit 30) (.lit 0) (.lit 1) (.lit 8) (.lit 20) MapExpr.idM rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)

theorem qclaOutOfPlaceStd_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 16) [("n", 5), ("lg", 2)]
        (Circ.call "qclaOutOfPlaceStd" [.var "n", .var "lg"] MapExpr.idM))
      cxOutOfPlaceStdReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaOutOfPlaceStd_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") MapExpr.idM rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

/-- THE TWO SIDES REALLY ARE THE SAME NUMBER AT A NON-DEGENERATE WIDTH: Draper's
    `5·5 − 3·w(5) − 3·⌊log 5⌋ − 1 = 25 − 6 − 6 − 1 = 12` and the circuit's `5 + 7 = 12`. -/
theorem oop_toffoli_agrees_at_five_two :
    5 + carryToffN 5 2 = 12 ∧ 5 * 5 - 3 * binWeight 5 - 3 * 2 - 1 = 12 ∧ binWeight 5 = 2 :=
  ⟨by decide, by decide, by decide⟩

theorem qclaOutOfPlaceStd_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env (Circ.call "qclaOutOfPlaceStd" [.lit 5, .lit 2] MapExpr.idM))
      = none := rfl

theorem qclaOutOfPlaceStd_at_sixteen_peels_reads_the_vector :
    Circ.cost? [] []
      (elabAt cxGadgets [] 16 [] (Circ.call "qclaOutOfPlaceStd" [.lit 5, .lit 2] MapExpr.idM))
      = some { t := 84, toff := 12, cliff := 14 } := rfl

end FormalRV.Audit.CainXu2026.ResourceProof
