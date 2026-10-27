import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.QromSegCoh

/-!
# GidneyEkera2021 resource proof: `mulFromLowConst` and `cosetPrepFromZero`

The column of `mulFromLowConst`, the narrow-loop family: the context with `low` among its four
names (`geCtxMulLow`), the pins, cost witnesses and pricing lemmas (`mulAccConstLow_elab_cost`,
`mulFromLowConst_elab_cost`), the spec half with the `Σ` that narrows (`cliffMulFromLow_value`),
the column (`mulFromLowConst_R_count_parsed_holds`) and anti-vacuity with every `requires`
conjunct checked numerically. Then `cosetPrepFromZero`, re-closed against the circuit actually
shipped, which calls `mulFromLowConst` (`cosetPrepFromZero_elab_cost`,
`cosetPrepFromZero_R_count_parsed_holds`).
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- `Binding` carries `ctxOf`; without it `geCtx` would elaborate to an auto-bound implicit and
-- the theorems would be about nothing, which is why `autoImplicit` is off.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §16 `mulFromLowConst` — THE NARROW-LOOP FAMILY, AND THE COLUMN §14j SAID WAS MISSING

`50b5e466` added a SECOND multiply-accumulate family (`mulAccConstLow` / `mulFromLowConst`) whose
first loop runs to `low` rather than to `bits`, because `cosetPrepFromZero` feeds it a register that
holds `x < 2^cm`.  §14j named exactly what was missing to price it: `mulAccConstLow_elab_cost`,
`mulFromLowConst_elab_cost`, and the four `define` values `toffMulAccConstLow`,
`cliffMulAccConstLow`, `toffMulFromLow`, `cliffMulFromLow`.  This section is those six and nothing
else — **NO NEW RULE**; the fuel is `f + 17`, the SAME as `mulInPlaceConst`, because the descent has
the same depth.

ONLY THE **FIRST** LOOP NARROWS, and the artifact says so in two places at once: the circuit's
second statement is still `mulAccConst(bits, …)` and the `define` `cliffMulFromLow` still ends in
`cliffMulAccConst(bits, …)`.  A witness that narrowed both would be a DIFFERENT circuit; this column
prices the one that is shipped.

THE NUMBER, MEASURED BEFORE ANYTHING WAS PROVED.  At `bits = 3, low = 2, cst = 3, cstInv = 3`
(a genuine inverse pair, `3·3 = 9 ≡ 1 mod 8`) the elaborated circuit prices to
`{ t := 210, toff := 30, cliff := 85 }`:
  * `toffMulFromLow(3,2) = 2·(2·3) + 3·(2·3) = 12 + 18 = 30`, `t = 7·30 = 210`;
  * `cliffMulFromLow(3,3,3,2) = (16+16) + 9 + (16+14+14) = 32 + 9 + 44 = 85`.
`mulFromLowConst_circuit_costs_thirty_toffoli` pins it live. -/

/-! ### §16a THE CONTEXT — FOUR NAMES, AND `low` IS ONE OF THEM

`mulFromLowConst`'s `resource` line reads `bits`, `low`, `cst` and `cstInv`.  Reusing `geCtxMul`
would have evaluated `low` to `0` (`specFreeName` vacuity) and proved a column about an EMPTY first
loop — a smaller, false number that no build would have flagged. -/
noncomputable def geCtxMulLow (dim bits low cst cstInv : Nat) : Ctx :=
  ctxOf geTopReq dim [("bits", bits), ("low", low), ("cst", cst), ("cstInv", cstInv)]

theorem geCtxMulLow_vars (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("low", ((low : ℕ) : ℂ)),
       ("cst", ((cst : ℕ) : ℂ)), ("cstInv", ((cstInv : ℕ) : ℂ))] := rfl

theorem look_lbits (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "bits" = ((bits : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

theorem look_llow (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "low" = ((low : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

theorem look_lcst (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "cst" = ((cst : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

theorem look_lcstInv (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "cstInv" = ((cstInv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

/-! ### §16b THE `*_defines` PINS — `rfl` AGAINST `geGadgets` -/

theorem mulAccConstLow_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "mulAccConstLow" = some d
      ∧ d.params = ["bits", "low", "cst", "srcBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "low")
            (Circ.call "ctrlAddConst"
              [.var "bits",
               GExpr.mod (GExpr.mul (.var "cst") (GExpr.pow (.lit 2) (.var "i")))
                         (GExpr.pow (.lit 2) (.var "bits")),
               GExpr.add (.var "srcBase") (.var "i"),
               .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- THE SECOND CALL IS `mulAccConst`, NOT `mulAccConstLow` — the narrowing is ONE-SIDED and this
`rfl` pin is where the artifact says so. -/
theorem mulFromLowConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "mulFromLowConst" = some d
      ∧ d.params = ["bits", "low", "cst", "cstInv", "regBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "mulAccConstLow"
              [.var "bits", .var "low", .var "cst", .var "regBase", .var "accBase",
               .var "addBase"]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "accYSwapG"
                [.var "bits", .var "regBase", .lit 1, .var "accBase", .lit 1]
                (MapExpr.gen (.var "#i")))
              (Circ.call "mulAccConst"
                [.var "bits",
                 GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.var "bits")) (.var "cstInv"))
                           (GExpr.pow (.lit 2) (.var "bits")),
                 .var "regBase", .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §16c THE COST WITNESSES

SPELLED TO MATCH THE `define` CHAIN'S EVALUATION ORDER, as §14c's note demands: `toff` is
`low * (2 * bits) + bits * (2 * bits)` and NOT `(low + bits) * 2 * bits`. -/

/-- the `low`-wide twin of `mulAccCliffN`.  Note the `bits` in `popcN _ bits` does NOT narrow —
only the RANGE does; that is exactly what `cliffMulAccConstLow`'s `Σ i < low` says. -/
def mulAccLowCliffN (bits cst low : Nat) : Nat :=
  ∑ i ∈ Finset.range low,
    (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN ((cst * 2 ^ i) % 2 ^ bits) bits + 4 * bits)

def mulAccConstLowCost (bits low cst : Nat) : Cost :=
  { t := 7 * (low * (2 * bits)), toff := low * (2 * bits), cliff := mulAccLowCliffN bits cst low }

def mulFromLowCliffN (bits cst cstInv low : Nat) : Nat :=
  mulAccLowCliffN bits cst low + 3 * bits + mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits)

def mulFromLowCost (bits low cst cstInv : Nat) : Cost :=
  { t := 7 * (low * (2 * bits) + bits * (2 * bits)),
    toff := low * (2 * bits) + bits * (2 * bits),
    cliff := mulFromLowCliffN bits cst cstInv low }

/-! ### §16d THE PRICING LEMMAS -/

/-- **THE NARROW VARYING-CELL LOOP.**  Identical to `mulAccConst_elab_cost` except that the
bound expression is `low`; the CELL is the same `ctrlAddConst` at the same moving constant, which is
why the two families share `ctrlAddConstCost`. -/
theorem mulAccConstLow_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE lowE cstE srcBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits low cst : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hlow : lowE.eval eenv aenv = low)
    (hcst : cstE.eval eenv aenv = cst) :
    (elabAt geGadgets aenv (f + 14) eenv
        (Circ.call "mulAccConstLow" [bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE] m)).costN?
        0 lenv aenv
      = some (mulAccConstLowCost bits low cst) := by
  subst hbits; subst hlow; subst hcst
  obtain ⟨d, hfind, hparams, hbody⟩ := mulAccConstLow_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (lowE.eval eenv aenv))
          (Circ.call "ctrlAddConst"
            [.lit (bitsE.eval eenv aenv),
             GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                                  (GExpr.pow (.lit 2) (.var "i")))
                       (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
             GExpr.add (.lit (srcBaseE.eval eenv aenv)) (.var "i"),
             .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 12) (("i", (0 : Nat) + k) :: eenv)
        (Circ.call "ctrlAddConst"
          [.lit (bitsE.eval eenv aenv),
           GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                                (GExpr.pow (.lit 2) (.var "i")))
                     (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
           GExpr.add (.lit (srcBaseE.eval eenv aenv)) (.var "i"),
           .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
      = some (ctrlAddConstCost (bitsE.eval eenv aenv)
                ((cstE.eval eenv aenv * 2 ^ k) % 2 ^ (bitsE.eval eenv aenv))) := by
    intro k
    rw [Nat.zero_add]
    exact ctrlAddConst_elab_cost (("i", k) :: eenv) lenv f _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl _ _ rfl rfl
  show (elabAt geGadgets aenv (f + 12 + 2) eenv
    (Circ.call "mulAccConstLow" [bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE] m)).costN?
      0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 12) hfind
    [bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE] hm rfl hsub
    (fun k => ctrlAddConstCost (bitsE.eval eenv aenv)
                ((cstE.eval eenv aenv * 2 ^ k) % 2 ^ (bitsE.eval eenv aenv))) hcell) ?_
  have htrip : (GExpr.lit (lowE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = lowE.eval eenv aenv := by simp [nexpr_eval]
  rw [htrip]
  simp only [Option.some_inj, mulAccConstLowCost, mulAccLowCliffN, ctrlAddConstCost, Cost.mk.injEq]
  and_intros <;>
    first
      | (rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring)
      | rfl
      | trivial
      | simp

theorem mulFromLowConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE lowE cstE cstInvE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits low cst cstInv : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hlow : lowE.eval eenv aenv = low)
    (hcst : cstE.eval eenv aenv = cst) (hcstInv : cstInvE.eval eenv aenv = cstInv) :
    (elabAt geGadgets aenv (f + 17) eenv
        (Circ.call "mulFromLowConst"
          [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
      = some (mulFromLowCost bits low cst cstInv) := by
  subst hbits; subst hlow; subst hcst; subst hcstInv
  obtain ⟨d, hfind, hparams, hbody⟩ := mulFromLowConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "mulAccConstLow"
            [.lit (bitsE.eval eenv aenv), .lit (lowE.eval eenv aenv),
             .lit (cstE.eval eenv aenv), .lit (regBaseE.eval eenv aenv),
             .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "accYSwapG"
              [.lit (bitsE.eval eenv aenv), .lit (regBaseE.eval eenv aenv), .lit 1,
               .lit (accBaseE.eval eenv aenv), .lit 1]
              (MapExpr.gen (.var "#i")))
            (Circ.call "mulAccConst"
              [.lit (bitsE.eval eenv aenv),
               GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv)))
                                    (.lit (cstInvE.eval eenv aenv)))
                         (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
               .lit (regBaseE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 16 + 1) eenv
    (Circ.call "mulFromLowConst"
      [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 16) eenv hfind
        [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] hm, hsub,
      show f + 16 = f + 15 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (mulAccConstLow_elab_cost eenv lenv (f + 1) _ _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
      (bitsE.eval eenv aenv) (lowE.eval eenv aenv) (cstE.eval eenv aenv)
      (by first | rfl | simp [nexpr_eval]) (by first | rfl | simp [nexpr_eval])
      (by first | rfl | simp [nexpr_eval]))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (accYSwapG_elab_cost eenv lenv (f + 8) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (by first | rfl | simp [nexpr_eval]))
      (mulAccConst_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv)
        ((2 ^ bitsE.eval eenv aenv - cstInvE.eval eenv aenv) % 2 ^ bitsE.eval eenv aenv)
        (by first | rfl | simp [nexpr_eval])
        (by first | rfl | simp [nexpr_eval])))) ?_
  simp only [Option.some_inj, mulFromLowCost, mulFromLowCliffN, mulAccConstLowCost,
    mulAccConstCost, accYSwapCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega | ring | simp

/-! ### §16e THE SPEC HALF — four `define`s, and the Σ that narrows -/

theorem toffMulAccConstLow_lookup :
    geDefs.find? (fun p => p.1 == "toffMulAccConstLow")
      = some ("toffMulAccConstLow",
              { params := ["bits", "low"],
                body := SExpr.mul (.var "low") (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem toffMulFromLow_lookup :
    geDefs.find? (fun p => p.1 == "toffMulFromLow")
      = some ("toffMulFromLow",
              { params := ["bits", "low"],
                body := SExpr.add (.app "toffMulAccConstLow" [.var "bits", .var "low"])
                                  (.app "toffMulAccConst" [.var "bits"]) }) := rfl

theorem cliffMulAccConstLow_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulAccConstLow")
      = some ("cliffMulAccConstLow",
              { params := ["bits", "cst", "low"],
                body := SExpr.sum "i" (.var "low")
                          (.app "cliffCtrlAddConst"
                            [.var "bits",
                             .mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

theorem cliffMulFromLow_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulFromLow")
      = some ("cliffMulFromLow",
              { params := ["bits", "cst", "cstInv", "low"],
                body := SExpr.add
                          (.add (.app "cliffMulAccConstLow"
                                  [.var "bits", .var "cst", .var "low"])
                                (.mul (.lit 3) (.var "bits")))
                          (.app "cliffMulAccConst"
                            [.var "bits",
                             .mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv"))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

theorem toffMulAccConstLow_value (F : Nat) (c : Ctx) (B L : SExpr) (bits low : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "toffMulAccConstLow" [B, L])
      = ((low * (2 * bits) : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "toffMulAccConstLow" "bits" "low" _ toffMulAccConstLow_lookup (F + 1)
        c B L, hB (F + 1), hL (F + 1)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("low", ((low : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "low") = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 1) c1 _ _ low (2 * bits) (l2 (F + 1))
    (relocAdder_coef_value F c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

theorem toffMulFromLow_value (F : Nat) (c : Ctx) (B L : SExpr) (bits low : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "toffMulFromLow" [B, L])
      = ((low * (2 * bits) + bits * (2 * bits) : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "toffMulFromLow" "bits" "low" _ toffMulFromLow_lookup (F + 2) c B L,
      hB (F + 2), hL (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("low", ((low : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "low") = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _ (low * (2 * bits)) (bits * (2 * bits))
    (toffMulAccConstLow_value F c1 _ _ bits low l1 l2)
    (toffMulAccConst_value F c1 _ bits l1)

/-- **THE NARROWED Σ OVER A MOVING CONSTANT** — the spec-side twin of
`mulAccConstLow_elab_cost`.  The `Σ`'s bound is `low` and the popcount's WIDTH is still `bits`;
getting that pair the wrong way round is precisely the transcription error the two halves would
never catch separately. -/
theorem cliffMulAccConstLow_value (F : Nat) (c : Ctx) (B Cst L : SExpr) (bits cst low : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "cliffMulAccConstLow" [B, Cst, L])
      = ((mulAccLowCliffN bits cst low : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffMulAccConstLow" "bits" "cst" "low" _ cliffMulAccConstLow_lookup
        (F + 3) c B Cst L, hB (F + 3), hC (F + 3), hL (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ))
                      :: ("low", ((low : ℕ) : ℂ)) :: c.vars } with hc1
  have ll : c1.lookupVar "low" = ((low : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine (evalF_sum_nat geDefs (F + 3) c1 "i" (.var "low") _ low
      (fun j => 2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN ((cst * 2 ^ j) % 2 ^ bits) bits + 4 * bits)
      ?_ ?_).trans ?_
  · rw [evalF_var_any, ll]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have mb : ∀ f, SExpr.evalF geDefs f c2 (.var "bits") = ((bits : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mbv : c2.lookupVar "bits" = ((bits : ℕ) : ℂ) := by
      rw [hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mc : ∀ f, SExpr.evalF geDefs f c2 (.var "cst") = ((cst : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mi : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have harg : ∀ f, SExpr.evalF geDefs f c2
        (.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) (.var "bits")))
        = (((cst * 2 ^ j) % 2 ^ bits : ℕ) : ℂ) := by
      intro f
      exact evalF_mod_nat geDefs f c2 _ _ (cst * 2 ^ j) (2 ^ bits) (by positivity)
        (evalF_mul_nat geDefs f c2 _ _ cst (2 ^ j) (mc f)
          (evalF_pow_two_var geDefs f c2 "i" j mi))
        (evalF_pow_two_var geDefs f c2 "bits" bits mbv)
    exact cliffCtrlAdd_shape_value F c2 "cliffCtrlAddConst" _ _ bits ((cst * 2 ^ j) % 2 ^ bits)
      cliffCtrlAddConst_lookup mb harg
  · rw [list_map_sum_range]; rfl

/-- `hle : cstInv ≤ 2^bits` IS THE BLOCK'S OWN `requires cstInv < 2^bits`, for the reason
`cliffMulInPlace_value` records: `SExpr.evalF` subtracts in ℂ, ℕ truncates at zero. -/
theorem cliffMulFromLow_value (F : Nat) (c : Ctx) (B Cst CstInv L : SExpr)
    (bits cst cstInv low : Nat) (hle : cstInv ≤ 2 ^ bits)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ))
    (hI : ∀ f, SExpr.evalF geDefs f c CstInv = ((cstInv : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "cliffMulFromLow" [B, Cst, CstInv, L])
      = ((mulFromLowCliffN bits cst cstInv low : ℕ) : ℂ) := by
  rw [evalF_app4_unfold "cliffMulFromLow" "bits" "cst" "cstInv" "low" _ cliffMulFromLow_lookup
        (F + 4) c B Cst CstInv L, hB (F + 4), hC (F + 4), hI (F + 4), hL (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ))
                      :: ("cstInv", ((cstInv : ℕ) : ℂ)) :: ("low", ((low : ℕ) : ℂ))
                      :: c.vars } with hc1
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lbv : c1.lookupVar "bits" = ((bits : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lc : ∀ f, SExpr.evalF geDefs f c1 (.var "cst") = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have li : ∀ f, SExpr.evalF geDefs f c1 (.var "cstInv") = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ll : ∀ f, SExpr.evalF geDefs f c1 (.var "low") = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have harg : ∀ f, SExpr.evalF geDefs f c1
      (.mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv")) (.pow (.lit 2) (.var "bits")))
      = (((2 ^ bits - cstInv) % 2 ^ bits : ℕ) : ℂ) := by
    intro f
    exact evalF_mod_nat geDefs f c1 _ _ (2 ^ bits - cstInv) (2 ^ bits) (by positivity)
      (evalF_sub_nat geDefs f c1 _ _ (2 ^ bits) cstInv hle
        (evalF_pow_two_var geDefs f c1 "bits" bits lbv) (li f))
      (evalF_pow_two_var geDefs f c1 "bits" bits lbv)
  show SExpr.evalF geDefs (F + 4) c1 _ = _
  refine evalF_add_nat geDefs (F + 4) c1 _ _
    (mulAccLowCliffN bits cst low + 3 * bits)
    (mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits))
    (evalF_add_nat geDefs (F + 4) c1 _ _ (mulAccLowCliffN bits cst low) (3 * bits)
      (cliffMulAccConstLow_value F c1 _ _ _ bits cst low lb lc ll)
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 3 bits (evalF_lit_any geDefs (F + 4) c1 3)
        (lb (F + 4))))
    (cliffMulAccConst_value F c1 _ _ bits ((2 ^ bits - cstInv) % 2 ^ bits) lb harg)

/-! ### §16f THE PARSE PIN AND THE COLUMN -/

theorem mulFromLowConst_resource_is_the_parse :
    geMulLowReq.resource =
      [ (ResKey.toffoli, .app "toffMulFromLow" [.var "bits", .var "low"])
      , (ResKey.t, .mul (.lit 7) (.app "toffMulFromLow" [.var "bits", .var "low"]))
      , (ResKey.clifford,
         .app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

/-- **`mulFromLowConst`'s `resource` COLUMN HOLDS.**  FOUR of the six declared keys are among
the five `specCostOK` constrains (`toffoli`, `t`, `clifford`, `rot`, `meas` — all five of those, in
fact); `qubits` reads as `True` and is the last `trivial`. -/
theorem mulFromLowConst_R_count_parsed (dim bits low cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) :
    specCostOK geMulLowReq geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (mulFromLowCost bits low cst cstInv) := by
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lbits dim bits low cst cstInv
  have ll : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "low")
      = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_llow dim bits low cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcst dim bits low cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcstInv dim bits low cst cstInv
  have htoff : SExpr.evalF geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "toffMulFromLow" [.var "bits", .var "low"])
      = ((low * (2 * bits) + bits * (2 * bits) : ℕ) : ℂ) :=
    toffMulFromLow_value 61 _ _ _ bits low lb ll
  have hcliff : SExpr.evalF geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
      = ((mulFromLowCliffN bits cst cstInv low : ℕ) : ℂ) :=
    cliffMulFromLow_value 59 _ _ _ _ _ bits cst cstInv low hle lb lc li ll
  intro key val hmem
  rw [mulFromLowConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := low * (2 * bits) + bits * (2 * bits)) htoff
  · refine toI_of_natCast_eq (m := 7 * (low * (2 * bits) + bits * (2 * bits))) ?_
    rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
  · exact toI_of_natCast_eq (m := mulFromLowCliffN bits cst cstInv low) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- `qubits` is NOT a `specCostOK` key

/-- **`mulFromLowConst`'s COLUMN, WELDED.** -/
theorem mulFromLowConst_R_count_parsed_holds (dim bits low cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
    (bitsE lowE cstE cstInvE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbits : bitsE.eval env [] = bits) (hlow : lowE.eval env [] = low)
    (hcst : cstE.eval env [] = cst) (hcstInv : cstInvE.eval env [] = cstInv) :
    SpecCost env []
      (elabAt geGadgets [] (off + 17) env
        (Circ.call "mulFromLowConst"
          [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m))
      geMulLowReq geDefs 64 (geCtxMulLow dim bits low cst cstInv) :=
  Meaning.SpecCost.intro
    (mulFromLowConst_elab_cost env env off bitsE lowE cstE cstInvE regBaseE accBaseE addBaseE m hm
      bits low cst cstInv hbits hlow hcst hcstInv)
    (mulFromLowConst_R_count_parsed dim bits low cst cstInv hle)

/-! ### §16g ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`mulFromLowConst` at `bits = 3, low = 2, cst = 3, cstInv = 3, regBase = 0, accBase = 3,
addBase = 6`, `dim = 64`:
`0 < 3` ✓; `0 < 2` ✓; `2 ≤ 3` ✓; `3·3 % 8 = 9 % 8 = 1` ✓ (a GENUINE inverse pair, not `1·1`);
`3 < 8` ✓; `3 < 8` ✓; `0 + 3 ≤ 3` ✓; `3 + 3 ≤ 6` ✓; `6 + 3 + 1 = 10 ≤ 64` ✓.
AND THE `∀ x < 2^low` BINDER IS INHABITED — `2^2 = 4 > 0`, so `x = 0` is admissible; `low = bits`
recovers `mulInPlaceConst`'s statement, which is the sense in which the narrower `requires` is a
RE-DERIVATION and not a dodge. -/

theorem mulFromLowConst_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 17) []
        (Circ.call "mulFromLowConst"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      geMulLowReq geDefs 64 (geCtxMulLow 64 3 2 3 3) :=
  mulFromLowConst_R_count_parsed_holds 64 3 2 3 3 (by norm_num) [] 0
    (.lit 3) (.lit 2) (.lit 3) (.lit 3) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl rfl rfl rfl rfl

/-- AND THE NUMBER IS NOT `0`, and it is SMALLER than `mulInPlaceConst`'s at the same width —
`30` Toffoli against `36`, which is the whole content of the narrowing. -/
theorem mulFromLowConst_circuit_costs_thirty_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 30 []
        (Circ.call "mulFromLowConst"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      = some { t := 210, toff := 30, cliff := 85 } := rfl

theorem mulFromLowConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "mulFromLowConst"
        [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM) = none := rfl

/-- **THE COLUMN CAN REFUSE, AND `low` IS ONE OF THE THINGS IT REFUSES ON.**  Stated at an
ARBITRARY `Cost`, so it is about the column and not one unlucky number. -/
theorem mulFromLowConst_refutes_a_wrong_clifford (dim bits low cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (kc : Cost)
    (hk : kc.cliff ≠ mulFromLowCliffN bits cst cstInv low) :
    ¬ specCostOK geMulLowReq geDefs 64 (geCtxMulLow dim bits low cst cstInv) kc := by
  intro h
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lbits dim bits low cst cstInv
  have ll : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "low")
      = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_llow dim bits low cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcst dim bits low cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcstInv dim bits low cst cstInv
  have hcliff : SExpr.evalF geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
      = ((mulFromLowCliffN bits cst cstInv low : ℕ) : ℂ) :=
    cliffMulFromLow_value 59 _ _ _ _ _ bits cst cstInv low hle lb lc li ll
  have hmem : (ResKey.clifford,
      SExpr.app "cliffMulFromLow"
        [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv", SExpr.var "low"])
      ∈ geMulLowReq.resource := by
    rw [mulFromLowConst_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF geDefs 64
      (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "cliffMulFromLow"
        [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv", SExpr.var "low"])) :=
    h _ _ hmem
  rw [← toI_of_natCast_eq (m := mulFromLowCliffN bits cst cstInv low) hcliff] at h2
  exact hk (by exact_mod_cast h2)

/-- AND THE CONTROL IS INHABITED — at `(3,2,3,3)` the true value is `85`, so `84` is REJECTED. -/
theorem mulFromLowConst_refutes_eightyfour :
    ¬ specCostOK geMulLowReq geDefs 64 (geCtxMulLow 64 3 2 3 3) { cliff := 84 } :=
  mulFromLowConst_refutes_a_wrong_clifford 64 3 2 3 3 (by norm_num) { cliff := 84 }
    (by
      first
        | decide
        | norm_num [mulFromLowCliffN, mulAccLowCliffN, mulAccCliffN,
            FormalRV.QParamSpec.BasisCostAlgebra.popcN, Finset.sum_range_succ])

/-- **AND THE NARROWING IS LOAD-BEARING, PROVED AS A `¬`.**  `mulInPlaceConst`'s Clifford count
at the same `(bits, cst, cstInv)` is `99`, `mulFromLowConst`'s at `low = 2` is `85`: a column that
re-used the FULL-width `define` for the narrow gadget would be FALSE.  This is the negative control
that the `low` in the `Σ` bound is not decorative. -/
theorem mulFromLowConst_refutes_the_full_width_clifford :
    ¬ specCostOK geMulLowReq geDefs 64 (geCtxMulLow 64 3 2 3 3)
        { cliff := mulInPlaceCliffN 3 3 3 } :=
  mulFromLowConst_refutes_a_wrong_clifford 64 3 2 3 3 (by norm_num)
    { cliff := mulInPlaceCliffN 3 3 3 }
    (by
      first
        | decide
        | norm_num [mulInPlaceCliffN, mulFromLowCliffN, mulAccLowCliffN, mulAccCliffN,
            FormalRV.QParamSpec.BasisCostAlgebra.popcN, Finset.sum_range_succ])

-- §16 — the narrow-loop family (2026-08-25)
#print axioms mulAccConstLow_defines
#print axioms mulFromLowConst_defines
#print axioms mulAccConstLow_elab_cost
#print axioms mulFromLowConst_elab_cost
#print axioms toffMulAccConstLow_value
#print axioms toffMulFromLow_value
#print axioms cliffMulAccConstLow_value
#print axioms cliffMulFromLow_value
#print axioms mulFromLowConst_resource_is_the_parse
#print axioms mulFromLowConst_R_count_parsed
#print axioms mulFromLowConst_R_count_parsed_holds
#print axioms mulFromLowConst_column_is_satisfiable
#print axioms mulFromLowConst_circuit_costs_thirty_toffoli
#print axioms mulFromLowConst_unelaborated_call_refuses_to_price
#print axioms mulFromLowConst_refutes_a_wrong_clifford
#print axioms mulFromLowConst_refutes_eightyfour
#print axioms mulFromLowConst_refutes_the_full_width_clifford

/-! ## §17 ✅ `cosetPrepFromZero` — **THE RETRACTED COLUMN, RE-CLOSED AGAINST THE CURRENT ARTIFACT**

§14j retracted this column on 2026-08-25 because commit `50b5e466` replaced `mulInPlaceConst` by
`mulFromLowConst` inside the gadget: the subject CIRCUIT ceased to exist, and five `rfl` pins failed
at once as soon as anything forced a re-parse.  §16 supplies the four `define` values and the two
pricing lemmas §14j named as missing, so the column is re-stated here **about the circuit that is
actually shipped** — the commented-out §14 declarations are left in place as the record of what was
claimed about the old one.

THE `resource` LINE MOVED TOO: `toffCosetPrep` now takes `(bits, cm)` and `cliffCosetPrep`
delegates to `cliffMulFromLow`.  Both lookups below are `rfl` against the CURRENT parse. -/

theorem cosetPrepFromZero_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cosetPrepFromZero" = some d
      ∧ d.params = ["bits", "cm", "N", "Ninv", "k", "regBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "hadamards" [.var "regBase", .var "cm"] (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "mulFromLowConst"
                [.var "bits", .var "cm", .var "N", .var "Ninv", .var "regBase", .var "accBase",
                 .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "addConstInto"
                [.var "bits", .var "k", .var "regBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- SPELLED IN THE `define` CHAIN'S ORDER: `toffCosetPrep(bits, cm) = toffMulFromLow(bits, cm)
    + toffRelocAdder(bits)`, i.e. `(cm·(2·bits) + bits·(2·bits)) + 2·bits`. -/
def cosetPrepLowCost (bits cm nn ninv kk : Nat) : Cost :=
  { t := 7 * (cm * (2 * bits) + bits * (2 * bits) + 2 * bits),
    toff := cm * (2 * bits) + bits * (2 * bits) + 2 * bits,
    cliff := cm + mulFromLowCliffN bits nn ninv cm
             + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kk bits + 4 * bits) }

/-- THE FUEL IS STILL `f + 20`.  `mulFromLowConst` costs the same `+17` as the `mulInPlaceConst`
it replaced — the descent gained a `define` level on the SPEC side, not a call level on the CIRCUIT
side, and saying which is which is the point. -/
theorem cosetPrepFromZero_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits cm nn ninv kv : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hcm : cmE.eval eenv aenv = cm)
    (hnn : nnE.eval eenv aenv = nn) (hni : ninvE.eval eenv aenv = ninv)
    (hk : kE.eval eenv aenv = kv) :
    (elabAt geGadgets aenv (f + 20) eenv
        (Circ.call "cosetPrepFromZero"
          [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
      = some (cosetPrepLowCost bits cm nn ninv kv) := by
  subst hbits; subst hcm; subst hnn; subst hni; subst hk
  obtain ⟨d, hfind, hparams, hbody⟩ := cosetPrepFromZero_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "hadamards"
            [.lit (regBaseE.eval eenv aenv), .lit (cmE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "mulFromLowConst"
              [.lit (bitsE.eval eenv aenv), .lit (cmE.eval eenv aenv),
               .lit (nnE.eval eenv aenv), .lit (ninvE.eval eenv aenv),
               .lit (regBaseE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "addConstInto"
              [.lit (bitsE.eval eenv aenv), .lit (kE.eval eenv aenv),
               .lit (regBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 19 + 1) eenv
    (Circ.call "cosetPrepFromZero"
      [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 19) eenv hfind
        [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] hm, hsub,
      show f + 19 = f + 18 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 18 = f + 17 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (hadamards_elab_cost eenv lenv (f + 15) _ _ (MapExpr.gen (.var "#i")) rfl
      (cmE.eval eenv aenv) (by first | rfl | simp [nexpr_eval]))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (mulFromLowConst_elab_cost eenv lenv f _ _ _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (cmE.eval eenv aenv) (nnE.eval eenv aenv) (ninvE.eval eenv aenv)
        (by first | rfl | simp [nexpr_eval]) (by first | rfl | simp [nexpr_eval])
        (by first | rfl | simp [nexpr_eval]) (by first | rfl | simp [nexpr_eval]))
      (addConstInto_elab_cost eenv lenv (f + 5) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (kE.eval eenv aenv)
        (by first | rfl | simp [nexpr_eval]) (by first | rfl | simp [nexpr_eval])))) ?_
  simp only [Option.some_inj, cosetPrepLowCost, hadamardsCost, mulFromLowCost, mulFromLowCliffN,
    addConstIntoCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega | ring | simp

/-! ### §17b THE SPEC HALF — the two `define`s that MOVED -/

theorem toffCosetPrep_lookup :
    geDefs.find? (fun p => p.1 == "toffCosetPrep")
      = some ("toffCosetPrep",
              { params := ["bits", "cm"],
                body := SExpr.add (.app "toffMulFromLow" [.var "bits", .var "cm"])
                                  (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffCosetPrep_lookup :
    geDefs.find? (fun p => p.1 == "cliffCosetPrep")
      = some ("cliffCosetPrep",
              { params := ["bits", "cm", "N", "Ninv", "k"],
                body := SExpr.add
                          (.add (.var "cm")
                                (.app "cliffMulFromLow"
                                  [.var "bits", .var "N", .var "Ninv", .var "cm"]))
                          (.app "cliffAddConstInto" [.var "bits", .var "k"]) }) := rfl

theorem toffCosetPrep_value (F : Nat) (c : Ctx) (B Cm : SExpr) (bits cm : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hcm : ∀ f, SExpr.evalF geDefs f c Cm = ((cm : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "toffCosetPrep" [B, Cm])
      = ((cm * (2 * bits) + bits * (2 * bits) + 2 * bits : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "toffCosetPrep" "bits" "cm" _ toffCosetPrep_lookup (F + 3) c B Cm,
      hB (F + 3), hcm (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "cm") = ((cm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 3) c1 _ _
    (cm * (2 * bits) + bits * (2 * bits)) (2 * bits)
    (toffMulFromLow_value F c1 _ _ bits cm l1 l2)
    (relocAdder_coef_value (F + 2) c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

theorem cliffCosetPrep_value (F : Nat) (c : Ctx) (B Cm Nn Ninv K : SExpr)
    (bits cm nn ninv kv : Nat) (hle : ninv ≤ 2 ^ bits)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hcm : ∀ f, SExpr.evalF geDefs f c Cm = ((cm : ℕ) : ℂ))
    (hn : ∀ f, SExpr.evalF geDefs f c Nn = ((nn : ℕ) : ℂ))
    (hi : ∀ f, SExpr.evalF geDefs f c Ninv = ((ninv : ℕ) : ℂ))
    (hk : ∀ f, SExpr.evalF geDefs f c K = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 6) c (SExpr.app "cliffCosetPrep" [B, Cm, Nn, Ninv, K])
      = ((cm + mulFromLowCliffN bits nn ninv cm
          + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits) : ℕ) : ℂ) := by
  rw [evalF_app5_unfold "cliffCosetPrep" "bits" "cm" "N" "Ninv" "k" _ cliffCosetPrep_lookup (F + 5)
        c B Cm Nn Ninv K, hB (F + 5), hcm (F + 5), hn (F + 5), hi (F + 5), hk (F + 5)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ))
                      :: ("N", ((nn : ℕ) : ℂ)) :: ("Ninv", ((ninv : ℕ) : ℂ))
                      :: ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lcm : ∀ f, SExpr.evalF geDefs f c1 (.var "cm") = ((cm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "N") = ((nn : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have li : ∀ f, SExpr.evalF geDefs f c1 (.var "Ninv") = ((ninv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lk : ∀ f, SExpr.evalF geDefs f c1 (.var "k") = ((kv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  show SExpr.evalF geDefs (F + 5) c1 _ = _
  refine evalF_add_nat geDefs (F + 5) c1 _ _
    (cm + mulFromLowCliffN bits nn ninv cm)
    (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits)
    (evalF_add_nat geDefs (F + 5) c1 _ _ cm (mulFromLowCliffN bits nn ninv cm)
      (lcm (F + 5))
      (cliffMulFromLow_value F c1 _ _ _ _ bits nn ninv cm hle lb ln li lcm))
    (cliffCtrlAdd_shape_value (F + 2) c1 "cliffAddConstInto" _ _ bits kv
      cliffAddConstInto_lookup lb lk)

/-! ### §17c THE PARSE PIN AND THE COLUMN -/

theorem cosetPrepFromZero_resource_is_the_parse :
    geCosetReq.resource =
      [ (ResKey.toffoli, .app "toffCosetPrep" [.var "bits", .var "cm"])
      , (ResKey.t, .mul (.lit 7) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
      , (ResKey.clifford,
         .app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

theorem cosetPrepFromZero_R_count_parsed (dim bits cm nn ninv kv : Nat)
    (hle : ninv ≤ 2 ^ bits) :
    specCostOK geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
      (cosetPrepLowCost bits cm nn ninv kv) := by
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have lcm : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "cm")
      = ((cm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have ln : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "N")
      = ((nn : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have li : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "Ninv")
      = ((ninv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have lk : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "k")
      = ((kv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have htoff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
      (SExpr.app "toffCosetPrep" [.var "bits", .var "cm"])
      = ((cm * (2 * bits) + bits * (2 * bits) + 2 * bits : ℕ) : ℂ) :=
    toffCosetPrep_value 60 _ _ _ bits cm lb lcm
  have hcliff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
      (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
      = ((cm + mulFromLowCliffN bits nn ninv cm
          + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits) : ℕ) : ℂ) :=
    cliffCosetPrep_value 58 _ _ _ _ _ _ bits cm nn ninv kv hle lb lcm ln li lk
  intro key val hmem
  rw [cosetPrepFromZero_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := cm * (2 * bits) + bits * (2 * bits) + 2 * bits) htoff
  · refine toI_of_natCast_eq
      (m := 7 * (cm * (2 * bits) + bits * (2 * bits) + 2 * bits)) ?_
    rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
  · exact toI_of_natCast_eq
      (m := cm + mulFromLowCliffN bits nn ninv cm
              + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits)) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- `qubits` is NOT a `specCostOK` key

theorem cosetPrepFromZero_R_count_parsed_holds (dim bits cm nn ninv kv : Nat)
    (hle : ninv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
    (bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbits : bitsE.eval env [] = bits) (hcm : cmE.eval env [] = cm)
    (hnn : nnE.eval env [] = nn) (hni : ninvE.eval env [] = ninv) (hk : kE.eval env [] = kv) :
    SpecCost env []
      (elabAt geGadgets [] (off + 20) env
        (Circ.call "cosetPrepFromZero"
          [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m))
      geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv) :=
  Meaning.SpecCost.intro
    (cosetPrepFromZero_elab_cost env env off bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE m hm
      bits cm nn ninv kv hbits hcm hnn hni hk)
    (cosetPrepFromZero_R_count_parsed dim bits cm nn ninv kv hle)

/-! ### §17d ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`cosetPrepFromZero` at `bits = 3, cm = 2, N = 5, Ninv = 5, k = 1, regBase = 0, accBase = 3,
addBase = 6`, `dim = 64`:
`0 < 2` ✓; `2 ≤ 3` ✓; `1 < 5` ✓; `5 % 2 = 1` ✓; `5·5 % 8 = 25 % 8 = 1` ✓; `5 < 8` ✓; `5 < 8` ✓;
`0 + 3 ≤ 3` ✓; `3 + 3 ≤ 6` ✓; `6 + 3 + 1 = 10 ≤ 64` ✓.  **EVERY conjunct of the block's own
`requires`, at the same point the live `Circ.cost?` pin measures.** -/

theorem cosetPrepFromZero_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 20) []
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      geCosetReq geDefs 64 (geCtxCoset 64 3 2 5 5 1) :=
  cosetPrepFromZero_R_count_parsed_holds 64 3 2 5 5 1 (by norm_num) [] 0
    (.lit 3) (.lit 2) (.lit 5) (.lit 5) (.lit 1) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl
    rfl rfl rfl rfl rfl

-- §17 — the re-closed coset-prep column (2026-08-25)
#print axioms cosetPrepFromZero_defines
#print axioms cosetPrepFromZero_elab_cost
#print axioms toffCosetPrep_lookup
#print axioms cliffCosetPrep_lookup
#print axioms toffCosetPrep_value
#print axioms cliffCosetPrep_value
#print axioms cosetPrepFromZero_resource_is_the_parse
#print axioms cosetPrepFromZero_R_count_parsed
#print axioms cosetPrepFromZero_R_count_parsed_holds
#print axioms cosetPrepFromZero_column_is_satisfiable

end FormalRV.Audit.GidneyEkera2021.ResourceProof
