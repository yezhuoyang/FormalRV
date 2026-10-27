import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Loops.InPlace

/-!
# CainXu2026 resource proof: the runway adders

The columns of `qclaRunwayAdd` and `qclaRunwayAddC`, the gadget App. F replaces: a `for` over
`pieceCount(bits, gSep)` trips of `qclaPieceAddC → qclaInPlace`. The circuit half is
`Grover.cost_call_forRange_const` at a cell that is a call with a proved cost lemma
(`qclaRunwayAdd_elab_cost`, `qclaRunwayAddC_elab_cost`); the spec half reads `pieceCount` through
`ceilDiv` and `SExpr.fdiv` as `⌈bits/gSep⌉` (`pieceCount_value_at`, `toffRunwayQ_at_ctx`,
`runway_spec_half`), with negative controls and a fuel control.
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

/-! ## §18 **THE RUNWAY ADDERS — `qclaRunwayAdd` AND `qclaRunwayAddC`, THE SUBSTITUTION
ITSELF**

`qclaRunwayAddC` IS THE ONE `GadgetDef` App. F REPLACES.  GE2021's `gRunwayAdd` is a `for` over
`pieceCount(bits, gSep)` trips of the RIPPLE-CARRY `relocAdder`; Cain–Xu's is the same loop over
`qclaPieceAddC → qclaInPlace`, the verified QCLA.  Both are a `for` over a CONSTANT cell, so the
circuit half is `Grover.cost_call_forRange_const` at a cell that is itself **a call with a proved
cost lemma** (§17d's `qclaPieceAdd_elab_cost` / `qclaPieceAddC_elab_cost`).  Nothing is unrolled and
no cost induction is written.

NO `costN?_env_congr` / `CostCallLoop` TRANSPORT IS NEEDED HERE, and that is worth recording
because the rail note calls that lemma "the hole under every loop whose cell is a call".  It is —
for a `<g>_cost` lemma stated with ONE environment in both positions.  **Every `*_elab_cost` in this
file takes `(eenv lenv : VarEnv) SEPARATELY`**, so `hcell`'s `elabAt … ((v, lo + k) :: eenv) … |>.costN?
0 lenv` instantiates verbatim.  That is the reason to keep the two-environment statement, and a
future consolidation that collapses `eenv`/`lenv` into one would BREAK these two columns.

THE DIVISION RUNS ON TWO RAILS, AND §18d IS WHERE THEY MEET.  The circuit's trip count is
`(bits + gSep − 1) / gSep` in ℕ — the `.prog` spells the `ceilDiv` out INLINE, because a `define`
call is refused inside a gadget body — while the `resource` line writes `pieceCount(bits, gSep)`,
which unfolds through `ceilDiv` to `SExpr.fdiv` in ℂ.  `QParamEval.evalF_fdiv_nat` is the bridge.
`hbs : 1 ≤ bits + gSep` IS LOAD-BEARING: `ceilDiv`'s body subtracts `1`, `evalF` subtracts in ℂ
and ℕ truncates, so the ℕ subtraction has to be exact.  Both gadgets' own `requires` assert
`0 < bits ∧ 0 < gSep`, strictly stronger, so this is the precondition CARRIED — not a new one. -/

/-! ### §18a THE `*_defines` PINS — `rfl` AGAINST `cxGadgets`
(`scripts/probes/ProbeCxRunway.lean`; `qclaRunwayAddC`'s addend argument repeats the whole `ceilDiv`
sub-tree inline, because the runway's addend block starts at `pieceCount·pieceLen`.) -/

theorem qclaRunwayAdd_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaRunwayAdd" = some d
      ∧ d.params = ["bits", "gSep", "pieceLen", "lg", "qbase", "ancBase"]
      ∧ d.body =
          Circ.forRange "p" (.lit 0)
            (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1)) (.var "gSep"))
            (Circ.call "qclaPieceAdd"
              [.var "pieceLen", .var "lg",
               GExpr.add (.var "qbase")
                 (GExpr.mul (.var "p")
                   (GExpr.add (GExpr.mul (.lit 2) (.var "pieceLen")) (.lit 1))),
               GExpr.add (.var "ancBase")
                 (GExpr.mul (.var "p")
                   (GExpr.add (GExpr.mul (.lit 2) (.var "pieceLen")) (.lit 1)))]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaRunwayAddC_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaRunwayAddC" = some d
      ∧ d.params = ["bits", "gSep", "pieceLen", "lg", "runBase", "ancBase"]
      ∧ d.body =
          Circ.forRange "p" (.lit 0)
            (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1)) (.var "gSep"))
            (Circ.call "qclaPieceAddC"
              [.var "pieceLen", .var "lg",
               GExpr.add (.var "runBase") (GExpr.mul (.var "p") (.var "pieceLen")),
               GExpr.add
                 (GExpr.add (.var "runBase")
                   (GExpr.mul
                     (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1))
                       (.var "gSep"))
                     (.var "pieceLen")))
                 (GExpr.mul (.var "p") (GExpr.add (.var "pieceLen") (.lit 1))),
               GExpr.add (.var "ancBase")
                 (GExpr.mul (.var "p")
                   (GExpr.add (GExpr.mul (.lit 2) (.var "pieceLen")) (.lit 1)))]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §18b THE COST WITNESS

SPELLED `pc * (7 * ipToffN pl lg)` AND NOT `7 * (pc * ipToffN pl lg)` ON PURPOSE: it is literally
what `cost_call_forRange_const` returns (`nv * c.t`), so §18c's last step is structural.  Written
the other way the goal would be a NONLINEAR ℕ identity in two unknowns and `omega` refuses those. -/

def runwayQCost (pc pl lg : Nat) : Cost :=
  { t := pc * (7 * ipToffN pl lg), toff := pc * ipToffN pl lg, cliff := pc * (6 * pl - 7) }

/-! ### §18c THE PRICING LEMMAS — the loop rule at a CALL cell -/

/-- **`qclaRunwayAdd`'s ELABORATED CALL COSTS `pieceCount · qclaInPlace(pieceLen)`.**
    `hpc` is the CIRCUIT's own ℕ division, handed in by the caller; nothing here assumes
    `gSep ∣ bits` or `0 < gSep`. -/
theorem qclaRunwayAdd_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE gSepE pieceLenE lgE qbaseE ancBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (pc pl lgv : Nat)
    (hpc : (bitsE.eval eenv aenv + gSepE.eval eenv aenv - 1) / gSepE.eval eenv aenv = pc)
    (hpl : pieceLenE.eval eenv aenv = pl) (hlg : lgE.eval eenv aenv = lgv) (hp : 2 < pl) :
    (elabAt cxGadgets aenv (f + 24) eenv
        (Circ.call "qclaRunwayAdd" [bitsE, gSepE, pieceLenE, lgE, qbaseE, ancBaseE] m)).costN?
          0 lenv aenv
      = some (runwayQCost pc pl lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaRunwayAdd_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, gSepE, pieceLenE, lgE, qbaseE, ancBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "p" (.lit 0)
          (GExpr.div (GExpr.sub (GExpr.add (.lit (bitsE.eval eenv aenv))
                                           (.lit (gSepE.eval eenv aenv))) (.lit 1))
                     (.lit (gSepE.eval eenv aenv)))
          (Circ.call "qclaPieceAdd"
            [.lit (pieceLenE.eval eenv aenv), .lit (lgE.eval eenv aenv),
             GExpr.add (.lit (qbaseE.eval eenv aenv))
               (GExpr.mul (.var "p")
                 (GExpr.add (GExpr.mul (.lit 2) (.lit (pieceLenE.eval eenv aenv))) (.lit 1))),
             GExpr.add (.lit (ancBaseE.eval eenv aenv))
               (GExpr.mul (.var "p")
                 (GExpr.add (GExpr.mul (.lit 2) (.lit (pieceLenE.eval eenv aenv))) (.lit 1)))]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 22 + 2) eenv
    (Circ.call "qclaRunwayAdd" [bitsE, gSepE, pieceLenE, lgE, qbaseE, ancBaseE] m)).costN?
      0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 22) hfind
    [bitsE, gSepE, pieceLenE, lgE, qbaseE, ancBaseE] hm rfl hsub (ipCost pl lgv) pc
    (by simpa using hpc)
    (fun k =>
      qclaPieceAdd_elab_cost (aenv := aenv) _ lenv f _ _ _ _ (MapExpr.gen (.var "#i")) rfl pl lgv
        (by simpa using hpl) (by simpa using hlg) hp)) ?_
  simp only [Option.some_inj, runwayQCost, ipCost, Cost.mk.injEq]
  and_intros <;> trivial

/-- **`qclaRunwayAddC` COSTS THE SAME**, on GE2021's CONTIGUOUS runway geometry.
    Same `resource` line, DIFFERENT wires — the substitution changes where each piece sits, not
    what it costs, which is exactly the claim App. F makes. -/
theorem qclaRunwayAddC_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE gSepE pieceLenE lgE runBaseE ancBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (pc pl lgv : Nat)
    (hpc : (bitsE.eval eenv aenv + gSepE.eval eenv aenv - 1) / gSepE.eval eenv aenv = pc)
    (hpl : pieceLenE.eval eenv aenv = pl) (hlg : lgE.eval eenv aenv = lgv) (hp : 2 < pl) :
    (elabAt cxGadgets aenv (f + 24) eenv
        (Circ.call "qclaRunwayAddC" [bitsE, gSepE, pieceLenE, lgE, runBaseE, ancBaseE] m)).costN?
          0 lenv aenv
      = some (runwayQCost pc pl lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaRunwayAddC_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, gSepE, pieceLenE, lgE, runBaseE, ancBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "p" (.lit 0)
          (GExpr.div (GExpr.sub (GExpr.add (.lit (bitsE.eval eenv aenv))
                                           (.lit (gSepE.eval eenv aenv))) (.lit 1))
                     (.lit (gSepE.eval eenv aenv)))
          (Circ.call "qclaPieceAddC"
            [.lit (pieceLenE.eval eenv aenv), .lit (lgE.eval eenv aenv),
             GExpr.add (.lit (runBaseE.eval eenv aenv))
               (GExpr.mul (.var "p") (.lit (pieceLenE.eval eenv aenv))),
             GExpr.add
               (GExpr.add (.lit (runBaseE.eval eenv aenv))
                 (GExpr.mul
                   (GExpr.div (GExpr.sub (GExpr.add (.lit (bitsE.eval eenv aenv))
                                                    (.lit (gSepE.eval eenv aenv))) (.lit 1))
                     (.lit (gSepE.eval eenv aenv)))
                   (.lit (pieceLenE.eval eenv aenv))))
               (GExpr.mul (.var "p")
                 (GExpr.add (.lit (pieceLenE.eval eenv aenv)) (.lit 1))),
             GExpr.add (.lit (ancBaseE.eval eenv aenv))
               (GExpr.mul (.var "p")
                 (GExpr.add (GExpr.mul (.lit 2) (.lit (pieceLenE.eval eenv aenv))) (.lit 1)))]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 22 + 2) eenv
    (Circ.call "qclaRunwayAddC" [bitsE, gSepE, pieceLenE, lgE, runBaseE, ancBaseE] m)).costN?
      0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 22) hfind
    [bitsE, gSepE, pieceLenE, lgE, runBaseE, ancBaseE] hm rfl hsub (ipCost pl lgv) pc
    (by simpa using hpc)
    (fun k =>
      qclaPieceAddC_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        pl lgv (by simpa using hpl) (by simpa using hlg) hp)) ?_
  simp only [Option.some_inj, runwayQCost, ipCost, Cost.mk.injEq]
  and_intros <;> trivial

/-! ### §18d THE SPEC HALF — `pieceCount` THROUGH `ceilDiv` THROUGH `SExpr.fdiv` -/

/-- `QParamEval.evalF_app_any` at a THREE-parameter `define`; §12a/§15f have the one- and
    two-parameter companions.  None of them is a second unfolding rule. -/
theorem evalF_app3_unfold (nm p q r : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun s => s.1 == nm) = some (nm, { params := [p, q, r], body := bd }))
    (F : Nat) (c : Ctx) (A B C : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C] _ hlk]; rfl

/-- …and at a FOUR-parameter one.  `toffRunwayQ(b, sep, plen, lg)` is the file's first. -/
theorem evalF_app4_unfold (nm p q r s : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun u => u.1 == nm) = some (nm, { params := [p, q, r, s], body := bd }))
    (F : Nat) (c : Ctx) (A B C D : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C, D])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C)
                        :: (s, SExpr.evalF cxDefs F c D) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C, D] _ hlk]; rfl

theorem pieceCount_lookup :
    cxDefs.find? (fun p => p.1 == "pieceCount")
      = some ("pieceCount", ⟨["bits", "gSep"], [], SExpr.app "ceilDiv" [.var "bits", .var "gSep"]⟩) := rfl

theorem ceilDiv_lookup :
    cxDefs.find? (fun p => p.1 == "ceilDiv")
      = some ("ceilDiv", ⟨["x", "y"], [],
          SExpr.fdiv (.sub (.add (.var "x") (.var "y")) (.lit 1)) (.var "y")⟩) := rfl

theorem toffRunwayQ_lookup :
    cxDefs.find? (fun p => p.1 == "toffRunwayQ")
      = some ("toffRunwayQ", ⟨["b", "sep", "plen", "lg"], [],
          SExpr.mul (.app "pieceCount" [.var "b", .var "sep"])
                    (.app "ipToff" [.var "plen", .var "lg"])⟩) := rfl

theorem cliffRunwayQ_lookup :
    cxDefs.find? (fun p => p.1 == "cliffRunwayQ")
      = some ("cliffRunwayQ", ⟨["b", "sep", "plen"], [],
          SExpr.mul (.app "pieceCount" [.var "b", .var "sep"])
                    (.app "ipCliffD" [.var "plen"])⟩) := rfl

/-- **`pieceCount(A, B)` READS AS `⌈b/sep⌉`, AT ARBITRARY ARGUMENTS.**
    `hbs` is the exactness of the ℕ subtraction inside `ceilDiv`, not a divisibility assumption:
    `evalF_fdiv_nat` needs no `0 < sep` because both rails return `0` on a zero divisor. -/
theorem pieceCount_value_at (F : Nat) (c : Ctx) (A B : SExpr) (bv sv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((sv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "pieceCount" [A, B])
      = (((bv + sv - 1) / sv : ℕ) : ℂ) := by
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app2_unfold "pieceCount" "bits" "gSep" _ pieceCount_lookup (F + 1) c A B, hA, hB]
  set c2 : Ctx :=
    { c with vars := ("bits", ((bv : ℕ) : ℂ)) :: ("gSep", ((sv : ℕ) : ℂ)) :: c.vars } with hc2
  have m1 : c2.lookupVar "bits" = ((bv : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
  have m2 : c2.lookupVar "gSep" = ((sv : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
  rw [evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup F c2 (.var "bits") (.var "gSep"),
      evalF_var_any, evalF_var_any, m1, m2]
  set c3 : Ctx :=
    { c2 with vars := ("x", ((bv : ℕ) : ℂ)) :: ("y", ((sv : ℕ) : ℂ)) :: c2.vars } with hc3
  have n1 : c3.lookupVar "x" = ((bv : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
  have n2 : c3.lookupVar "y" = ((sv : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
  exact evalF_fdiv_nat cxDefs F c3 _ _ (bv + sv - 1) sv
    (evalF_sub_nat cxDefs F c3 _ _ (bv + sv) 1 hbs
      (evalF_add_nat cxDefs F c3 _ _ bv sv
        (by rw [evalF_var_any]; exact n1) (by rw [evalF_var_any]; exact n2))
      (evalF_lit_any cxDefs F c3 1))
    (by rw [evalF_var_any]; exact n2)

/-- Bound to `bits`, `gSep`, `pieceLen` AND `lg` — the four names the runway lines mention. -/
noncomputable def cxCtxRW (dim b g p lg : Nat) : Ctx :=
  ctxOf cxTopReq dim [("bits", b), ("gSep", g), ("pieceLen", p), ("lg", lg)]

theorem cxCtxRW_vars (dim b g p lg : Nat) :
    (cxCtxRW dim b g p lg).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ))
      , ("pieceLen", ((p : ℕ) : ℂ)), ("lg", ((lg : ℕ) : ℂ)) ] := rfl

theorem look_bitsRW (dim b g p lg : Nat) :
    (cxCtxRW dim b g p lg).lookupVar "bits" = ((b : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxRW_vars]

theorem look_gSepRW (dim b g p lg : Nat) :
    (cxCtxRW dim b g p lg).lookupVar "gSep" = ((g : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxRW_vars]

theorem look_pieceLenRW (dim b g p lg : Nat) :
    (cxCtxRW dim b g p lg).lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxRW_vars]

theorem look_lgRW (dim b g p lg : Nat) :
    (cxCtxRW dim b g p lg).lookupVar "lg" = ((lg : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxRW_vars]

/-- **`toffRunwayQ(bits, gSep, pieceLen, lg)` READS AS `⌈bits/gSep⌉ · ipToffN(pieceLen, lg)`**
    — a `.app` inside a `.app` inside a `.app`, over BOTH the division bridge and the `wgt`/`ilog2`
    descent §17e opened.  `hgt`/`hlo`/`hhi` are `ipToff`'s side conditions AT THE PIECE WIDTH, not
    at `bits`: the runway's carry trees are `pieceLen` wide. -/
theorem toffRunwayQ_at_ctx (dim b g p lg : Nat) (hbs : 1 ≤ b + g)
    (hgt : 2 < p) (hlo : 2 ^ lg ≤ p) (hhi : p < 2 * 2 ^ lg) :
    SExpr.evalF cxDefs 64 (cxCtxRW dim b g p lg)
        (SExpr.app "toffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
      = ((((b + g - 1) / g) * ipToffN p lg : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app4_unfold "toffRunwayQ" "b" "sep" "plen" "lg" _ toffRunwayQ_lookup 63
        (cxCtxRW dim b g p lg) (.var "bits") (.var "gSep") (.var "pieceLen") (.var "lg")]
  simp only [evalF_var_any, look_bitsRW, look_gSepRW, look_pieceLenRW, look_lgRW]
  set c1 : Ctx :=
    { cxCtxRW dim b g p lg with
      vars := ("b", ((b : ℕ) : ℂ)) :: ("sep", ((g : ℕ) : ℂ)) :: ("plen", ((p : ℕ) : ℂ))
                :: ("lg", ((lg : ℕ) : ℂ)) :: (cxCtxRW dim b g p lg).vars } with hc1
  have l1 : c1.lookupVar "b" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "sep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "plen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "lg" = ((lg : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_mul_nat cxDefs 63 c1 _ _ ((b + g - 1) / g) (ipToffN p lg) ?_ ?_
  · exact pieceCount_value_at 61 c1 (.var "b") (.var "sep") b g
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2) hbs
  · exact ipToff_value_at 58 c1 (.var "plen") (.var "lg") p lg
      (by rw [evalF_var_any]; exact l3) (by rw [evalF_var_any]; exact l4) hgt hlo hhi

theorem cliffRunwayQ_at_ctx (dim b g p lg : Nat) (hbs : 1 ≤ b + g) (hgt : 2 < p) :
    SExpr.evalF cxDefs 64 (cxCtxRW dim b g p lg)
        (SExpr.app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])
      = ((((b + g - 1) / g) * (6 * p - 7) : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app3_unfold "cliffRunwayQ" "b" "sep" "plen" _ cliffRunwayQ_lookup 63
        (cxCtxRW dim b g p lg) (.var "bits") (.var "gSep") (.var "pieceLen")]
  simp only [evalF_var_any, look_bitsRW, look_gSepRW, look_pieceLenRW]
  set c1 : Ctx :=
    { cxCtxRW dim b g p lg with
      vars := ("b", ((b : ℕ) : ℂ)) :: ("sep", ((g : ℕ) : ℂ)) :: ("plen", ((p : ℕ) : ℂ))
                :: (cxCtxRW dim b g p lg).vars } with hc1
  have l1 : c1.lookupVar "b" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "sep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "plen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_mul_nat cxDefs 63 c1 _ _ ((b + g - 1) / g) (6 * p - 7) ?_ ?_
  · exact pieceCount_value_at 61 c1 (.var "b") (.var "sep") b g
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2) hbs
  · exact ipCliffD_value_at 62 c1 (.var "plen") p (by rw [evalF_var_any]; exact l3) hgt

/-! ### §18e THE PARSE PINS AND THE SPEC HALF -/

theorem qclaRunwayAdd_resource_is_the_parse :
    cxRunwayAddReq.resource =
      [ (ResKey.toffoli, .app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"]))
      , (ResKey.clifford, .app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add
          (.app "toffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
          (.app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])) ] := rfl

theorem qclaRunwayAddC_resource_is_the_parse :
    cxRunwayAddCReq.resource =
      [ (ResKey.toffoli, .app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"]))
      , (ResKey.clifford, .app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add
          (.app "toffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
          (.app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])) ] := rfl

/-- THE TWO RUNWAY COLUMNS SHARE ONE SPEC HALF — the parsed lines are IDENTICAL.  It is NOT one
    theorem about two blocks: each `*_resource_is_the_parse` is its own `rfl` against its own
    `qparmspec_def`, so a divergence between the two artifacts' lines would be caught there. -/
theorem runway_spec_half {B : SpecBlock} (dim b g p lg : Nat)
    (hB : B.resource =
      [ (ResKey.toffoli, .app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"]))
      , (ResKey.clifford, .app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add
          (.app "toffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
          (.app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])) ])
    (hbs : 1 ≤ b + g) (hgt : 2 < p) (hlo : 2 ^ lg ≤ p) (hhi : p < 2 * 2 ^ lg) :
    specCostOK B cxDefs 64 (cxCtxRW dim b g p lg)
      (runwayQCost ((b + g - 1) / g) p lg) := by
  intro key val hmem
  rw [hB] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (b + g - 1) / g * ipToffN p lg)
      (toffRunwayQ_at_ctx dim b g p lg hbs hgt hlo hhi)
  · refine toI_of_natCast_eq (m := (b + g - 1) / g * (7 * ipToffN p lg)) ?_
    rw [evalF_mul_any, evalF_lit_any, toffRunwayQ_at_ctx dim b g p lg hbs hgt hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := (b + g - 1) / g * (6 * p - 7))
      (cliffRunwayQ_at_ctx dim b g p lg hbs hgt)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

/-! ### §18f THE COLUMNS, WELDED -/

theorem qclaRunwayAdd_R_count_parsed_holds (dim b g p lg : Nat) (env : VarEnv) (off : Nat)
    (bitsE gSepE pieceLenE lgE qbaseE ancBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbE : bitsE.eval env [] = b) (hgE : gSepE.eval env [] = g)
    (hpE : pieceLenE.eval env [] = p) (hlgE : lgE.eval env [] = lg)
    (hbs : 1 ≤ b + g) (hgt : 2 < p) (hlo : 2 ^ lg ≤ p) (hhi : p < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 24) env
        (Circ.call "qclaRunwayAdd" [bitsE, gSepE, pieceLenE, lgE, qbaseE, ancBaseE] m))
      cxRunwayAddReq cxDefs 64 (cxCtxRW dim b g p lg) :=
  Meaning.SpecCost.intro
    (qclaRunwayAdd_elab_cost env env off bitsE gSepE pieceLenE lgE qbaseE ancBaseE m hm
      ((b + g - 1) / g) p lg (by rw [hbE, hgE]) hpE hlgE hgt)
    (runway_spec_half dim b g p lg qclaRunwayAdd_resource_is_the_parse hbs hgt hlo hhi)

theorem qclaRunwayAddC_R_count_parsed_holds (dim b g p lg : Nat) (env : VarEnv) (off : Nat)
    (bitsE gSepE pieceLenE lgE runBaseE ancBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbE : bitsE.eval env [] = b) (hgE : gSepE.eval env [] = g)
    (hpE : pieceLenE.eval env [] = p) (hlgE : lgE.eval env [] = lg)
    (hbs : 1 ≤ b + g) (hgt : 2 < p) (hlo : 2 ^ lg ≤ p) (hhi : p < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 24) env
        (Circ.call "qclaRunwayAddC" [bitsE, gSepE, pieceLenE, lgE, runBaseE, ancBaseE] m))
      cxRunwayAddCReq cxDefs 64 (cxCtxRW dim b g p lg) :=
  Meaning.SpecCost.intro
    (qclaRunwayAddC_elab_cost env env off bitsE gSepE pieceLenE lgE runBaseE ancBaseE m hm
      ((b + g - 1) / g) p lg (by rw [hbE, hgE]) hpE hlgE hgt)
    (runway_spec_half dim b g p lg qclaRunwayAddC_resource_is_the_parse hbs hgt hlo hhi)

/-! ### §18g ANTI-VACUITY AND THE CONTROLS

`qclaRunwayAdd`'s `requires` is `0 < bits ∧ 0 < gSep ∧ 2 < pieceLen ∧ 2^lg ≤ pieceLen ∧
pieceLen < 2·2^lg ∧ qbase + regWidth(bits,gSep,pieceLen) ≤ ancBase ∧
ancBase + regWidth(bits,gSep,pieceLen) ≤ dim`.  At `bits = 8, gSep = 4, pieceLen = 5, lg = 2,
qbase = 0, ancBase = 22, dim = 64`: `0 < 8` ✓, `0 < 4` ✓, `2 < 5` ✓, `4 ≤ 5` ✓, `5 < 8` ✓,
`pieceCount = ⌈8/4⌉ = 2` so `regWidth = 2·(2·5+1) = 22`, `0 + 22 ≤ 22` ✓, `22 + 22 = 44 ≤ 64` ✓.
EVERY conjunct checked numerically at a NON-DEGENERATE point (two pieces, not one). -/

theorem qclaRunwayAdd_column_is_satisfiable :
    SpecCost [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 24) [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)]
        (Circ.call "qclaRunwayAdd"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg", .lit 0, .lit 22] MapExpr.idM))
      cxRunwayAddReq cxDefs 64 (cxCtxRW 64 8 4 5 2) :=
  qclaRunwayAdd_R_count_parsed_holds 64 8 4 5 2
    [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)] 0
    (.var "bits") (.var "gSep") (.var "pieceLen") (.var "lg") (.lit 0) (.lit 22) MapExpr.idM
    rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem qclaRunwayAddC_column_is_satisfiable :
    SpecCost [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 24) [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)]
        (Circ.call "qclaRunwayAddC"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg", .lit 0, .lit 22] MapExpr.idM))
      cxRunwayAddCReq cxDefs 64 (cxCtxRW 64 8 4 5 2) :=
  qclaRunwayAddC_R_count_parsed_holds 64 8 4 5 2
    [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)] 0
    (.var "bits") (.var "gSep") (.var "pieceLen") (.var "lg") (.lit 0) (.lit 22) MapExpr.idM
    rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- THE NEGATIVE CONTROLS — an un-elaborated call refuses to price, so §18f's `∃` is evidence
    that no `.call` survived the elaboration. -/
theorem qclaRunwayAdd_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "qclaRunwayAdd"
          [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))
      = none := rfl

theorem qclaRunwayAddC_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "qclaRunwayAddC"
          [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))
      = none := rfl

/-- …AND THE FUEL IS REAL.  MEASURED, not guessed (`scripts/probes/ProbeCxRunwayPeels.lean`): at 20
    peels the inner `qclaPieceAdd → qclaInPlace` chain is still un-inlined and the walk REFUSES; at
    21 it reads TWO pieces of `qclaInPlace(5, 2)` — `2 · {t := 140, toff := 20, cliff := 23}`.
    `f + 24` in §18c is therefore a SUFFICIENT fuel, three peels of slack over the threshold at
    this width; the columns are stated at the polymorphic fuel, not at this numeral. -/
theorem qclaRunwayAdd_at_twenty_peels_refuses :
    Circ.cost? [] []
      (elabAt cxGadgets [] 20 []
        (Circ.call "qclaRunwayAdd"
          [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))
      = none := rfl

set_option maxHeartbeats 1000000 in
theorem qclaRunwayAdd_at_twentyone_peels_reads_two_pieces :
    Circ.cost? [] []
      (elabAt cxGadgets [] 21 []
        (Circ.call "qclaRunwayAdd"
          [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))
      = some { t := 280, toff := 40, cliff := 46 } := rfl

set_option maxHeartbeats 1000000 in
theorem qclaRunwayAddC_at_twentytwo_peels_reads_two_pieces :
    Circ.cost? [] []
      (elabAt cxGadgets [] 22 []
        (Circ.call "qclaRunwayAddC"
          [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))
      = some { t := 280, toff := 40, cliff := 46 } := rfl

/-- …and the two runway variants price IDENTICALLY on the same parameters while sitting on
    DIFFERENT wires — which is exactly the claim App. F's substitution makes.  `runwayQCost 2 5 2`
    is `{ t := 2·(7·20), toff := 2·20, cliff := 2·(6·5 − 7) }` = the vector both read. -/
theorem the_two_runways_agree_numerically :
    runwayQCost 2 5 2 = { t := 280, toff := 40, cliff := 46 } := by
  simp only [runwayQCost, ipToffN, carryToffN, lgM1N]
  decide

end FormalRV.Audit.CainXu2026.ResourceProof
