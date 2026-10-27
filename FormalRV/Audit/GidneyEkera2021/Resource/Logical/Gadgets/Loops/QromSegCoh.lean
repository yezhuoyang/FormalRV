import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.MulInPlaceSpec

/-!
# GidneyEkera2021 resource proof: `unaryQROMSegCoh`

The first recursive column. The fuel need not be fixed: the column is stated at fuel
`f + 6·d + 14` and proved by induction on the recursion depth `d` with `f` generalised
(`unaryQROM_elab_cost`). The tree has `2^d − 1` internal nodes and `2^d` leaves, and the leaf
total is the popcount `Σ` of the table entries (`qromLeafSum`, `qromLeafSum_succ`), which agrees
with the `.prog`'s `cliffQROM` as a sum by reflection. The spec half (`toffQROM_value`,
`measQROM_value`, `cliffQROM_value`), the column welded
(`unaryQROMSegCoh_R_count_parsed_holds`), anti-vacuity and the negative controls.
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

/-! ## §15 `unaryQROMSegCoh` — THE FIRST **GENUINELY RECURSIVE** COLUMN IN THIS TREE, AND
    THE RETRACTION OF "IT CANNOT BE STATED"

**§10.4 SAYS THIS UNIT IS BLOCKED, AND THE REASON IT GIVES IS WRONG.**  It reads: *"It is
genuinely RECURSIVE, so it is fuel-bounded: a `∀ d` claim at a FIXED fuel is FALSE past that fuel,
and no loop rule applies because there is no loop."*  Both halves of that sentence are true and the
conclusion drawn from them is not.  **THE FUEL DOES NOT HAVE TO BE FIXED.**  `elabAt`'s fuel is an
ordinary `Nat` argument, so the column can be stated at fuel `f + 6·d + 14` — a FUNCTION of the
recursion depth — and then proved by induction on `d` with `f` generalised.  No loop rule is needed
because the induction IS the recursion; `elabAt`'s own `call` rule is the peel.

THE SIX IS MEASURED, NOT CHOSEN.  One level of the body spends `call`(1) + `ite`(1) + seven `seq`s,
and the two recursive calls sit at `+10` and `+8` above the residual fuel `h`.  So the DEEPER call is
reached at `f + 6·(d−1) + 14` — the induction hypothesis at the SAME `f` — while the shallower one is
reached at `f + 6·d + 10 = (f+2) + 6·(d−1) + 14`, the hypothesis at `f + 2`.  Generalising `f` inside
the induction is what makes both instantiations legal, and it is the whole trick.

## WHAT THE TREE ACTUALLY COSTS, AND WHY THE ARRAY-Σ IS NOT A SECOND PROBLEM

`2^d − 1` internal nodes, each `CCX ; CX ; CX ; H ; measure ; when(H;CX;H;X)` =
`{ toff := 1, t := 7, cliff := 7, meas := 1 }`, and `2^d` leaves.  The leaf at recursion base `b`
runs `for j < W: if bit(T[tOff+b], W−1−j) then CX`, i.e. exactly the POPCOUNT of the low `W` bits of
`T[tOff+b]`.  The recursion visits bases `b` and `b + 2^(d−1)`, so the leaf bases enumerate
`base .. base + 2^d − 1` and the tree total is `Σ_{a<2^d} popcount_W (T[tOff+base+a])` — the
`.prog`'s own `cliffQROM` Σ, and `qromLeafSum_succ` is the `Finset.sum_range_add` split that proves
it.

`Finset.sum_range_reflect` is load-bearing: the `resource` line indexes bits by `j`, the CIRCUIT by
`W − 1 − j`.  Those agree only as SUMS, and at a table that is not bit-symmetric they are not
term-equal.

So the ARRAY-Σ half of this unit is `evalF_sum_nat`'s `.idx` arm exactly as §13 spent it; the
`clifford` key is the only one that reads `T`, and it needed no rule §13 did not already have.  The
blocker was never the array. -/

/-- `X + d − 1`, the ancilla/address wire an internal node touches. -/
private def wm1 (x : GExpr) (dd : GExpr) : GExpr := GExpr.sub (GExpr.add x dd) (.lit 1)

/-- `cb + 2^d − 2`, the record slot an internal node measures into. -/
private def slotE (cb dd : GExpr) : GExpr :=
  GExpr.sub (GExpr.add cb (GExpr.pow (.lit 2) dd)) (.lit 2)

/-- `posWire(posBase, posStride, segLen, segStride, i)` as the BODY spells it — inline, because a
`define` may not appear in a gadget body. -/
private def posE (posBase segStride posStride segLen jE : GExpr) : GExpr :=
  GExpr.add (GExpr.add posBase (GExpr.mul segStride (GExpr.div jE segLen)))
            (GExpr.mul posStride (GExpr.mod jE segLen))

/-- THE BODY PIN — `rfl` against `geGadgets`.  The recursive calls carry
`MapExpr.gen (GExpr.var "#i")`, which is what `@ id()` parses to; `isId` accepts it, which is why
`elab_call_idM` applies to the callee as well as to the caller. -/
theorem unaryQROMSegCoh_defines :
    ∃ dd : GadgetDef, GadgetEnv.find geGadgets "unaryQROMSegCoh" = some dd
      ∧ dd.params = ["d", "W", "addrBase", "ancBase", "posBase", "posStride", "segLen",
                     "segStride", "ctrl", "base", "tOff", "cb"]
      ∧ dd.body =
        Circ.ite (GPred.nonzero (.var "d"))
          (Circ.CCX (.var "ctrl") (wm1 (.var "addrBase") (.var "d"))
                                  (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.call "unaryQROMSegCoh"
              [GExpr.sub (.var "d") (.lit 1), .var "W", .var "addrBase", .var "ancBase",
               .var "posBase", .var "posStride", .var "segLen", .var "segStride",
               wm1 (.var "ancBase") (.var "d"),
               GExpr.add (.var "base") (GExpr.pow (.lit 2) (GExpr.sub (.var "d") (.lit 1))),
               .var "tOff", .var "cb"]
              (MapExpr.gen (GExpr.var "#i"))
           ⨾ Circ.CX (.var "ctrl") (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.call "unaryQROMSegCoh"
              [GExpr.sub (.var "d") (.lit 1), .var "W", .var "addrBase", .var "ancBase",
               .var "posBase", .var "posStride", .var "segLen", .var "segStride",
               wm1 (.var "ancBase") (.var "d"), .var "base", .var "tOff",
               GExpr.sub (GExpr.add (.var "cb")
                 (GExpr.pow (.lit 2) (GExpr.sub (.var "d") (.lit 1)))) (.lit 1)]
              (MapExpr.gen (GExpr.var "#i"))
           ⨾ Circ.CX (.var "ctrl") (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.H (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.measure (wm1 (.var "ancBase") (.var "d")) (slotE (.var "cb") (.var "d"))
           ⨾ Circ.cif (slotE (.var "cb") (.var "d"))
               (Circ.H (wm1 (.var "addrBase") (.var "d"))
                ⨾ Circ.CX (.var "ctrl") (wm1 (.var "addrBase") (.var "d"))
                ⨾ Circ.H (wm1 (.var "addrBase") (.var "d"))
                ⨾ Circ.X (wm1 (.var "ancBase") (.var "d"))))
          (Circ.forRange "j" (.lit 0) (.var "W")
            (Circ.ite (GPred.testBit (GExpr.idx "T" (GExpr.add (.var "tOff") (.var "base")))
                        (GExpr.sub (GExpr.sub (.var "W") (.lit 1)) (.var "j")))
              (Circ.CX (.var "ctrl")
                (posE (.var "posBase") (.var "segStride") (.var "posStride") (.var "segLen")
                  (GExpr.sub (GExpr.sub (.var "W") (.lit 1)) (.var "j"))))
              Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

/-- The body with every parameter substituted to a literal — what `elab_call_idM` hands back. -/
private def qromSub (dv Wv ab nb pb ps sl ss ct bs tf cb : Nat) : Circ :=
  Circ.ite (GPred.nonzero (.lit dv))
    (Circ.CCX (.lit ct) (wm1 (.lit ab) (.lit dv)) (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.call "unaryQROMSegCoh"
        [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
         .lit ss, wm1 (.lit nb) (.lit dv),
         GExpr.add (.lit bs) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))),
         .lit tf, .lit cb]
        (MapExpr.gen (GExpr.var "#i"))
     ⨾ Circ.CX (.lit ct) (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.call "unaryQROMSegCoh"
        [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
         .lit ss, wm1 (.lit nb) (.lit dv), .lit bs, .lit tf,
         GExpr.sub (GExpr.add (.lit cb) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))))
           (.lit 1)]
        (MapExpr.gen (GExpr.var "#i"))
     ⨾ Circ.CX (.lit ct) (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.H (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.measure (wm1 (.lit nb) (.lit dv)) (slotE (.lit cb) (.lit dv))
     ⨾ Circ.cif (slotE (.lit cb) (.lit dv))
         (Circ.H (wm1 (.lit ab) (.lit dv))
          ⨾ Circ.CX (.lit ct) (wm1 (.lit ab) (.lit dv))
          ⨾ Circ.H (wm1 (.lit ab) (.lit dv))
          ⨾ Circ.X (wm1 (.lit nb) (.lit dv))))
    (Circ.forRange "j" (.lit 0) (.lit Wv)
      (Circ.ite (GPred.testBit (GExpr.idx "T" (GExpr.add (.lit tf) (.lit bs)))
                  (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j")))
        (Circ.CX (.lit ct)
          (posE (.lit pb) (.lit ss) (.lit ps) (.lit sl)
            (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j"))))
        Circ.skip))

theorem qrom_subst {aenv : ArrEnv} (eenv : VarEnv)
    (dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE : GExpr) :
    ∀ dd : GadgetDef, GadgetEnv.find geGadgets "unaryQROMSegCoh" = some dd →
      dd.body.substE (dd.params.zip
        ([dE, WE, addrE, ancE, pbE, psE, slE, ssE, ctE, basE, offE, cbE].map
          (fun e => GExpr.lit (e.eval eenv aenv))))
      = qromSub (dE.eval eenv aenv) (WE.eval eenv aenv) (addrE.eval eenv aenv)
          (ancE.eval eenv aenv) (pbE.eval eenv aenv) (psE.eval eenv aenv)
          (slE.eval eenv aenv) (ssE.eval eenv aenv) (ctE.eval eenv aenv)
          (basE.eval eenv aenv) (offE.eval eenv aenv) (cbE.eval eenv aenv) := by
  intro dd hfind
  obtain ⟨dd', hfind', hparams, hbody⟩ := unaryQROMSegCoh_defines
  rw [hfind'] at hfind
  cases hfind
  rw [hparams, hbody]
  rfl

/-- popcount of the low `W` bits — what one QROM leaf emits, one `CX` per set bit. -/
def popW (Wv x : Nat) : Nat := ∑ j ∈ Finset.range Wv, (if x.testBit j then 1 else 0)

/-- the tree's leaf contribution: the `.prog`'s `Σ a < 2^d . Σ j < W . bit(T[tOff+base+a], j)`. -/
def qromLeafSum (Wv tOff : Nat) (tb : Nat → Nat) (base dv : Nat) : Nat :=
  ∑ a ∈ Finset.range (2 ^ dv), popW Wv (tb (tOff + base + a))

/-- the cost witness, spelled to match `toffQROM` / `measQROM` / `cliffQROM`. -/
def qromCost (Wv tOff : Nat) (tb : Nat → Nat) (base dv : Nat) : Cost :=
  { t := 7 * (2 ^ dv - 1), toff := 2 ^ dv - 1,
    cliff := 7 * (2 ^ dv - 1) + qromLeafSum Wv tOff tb base dv, meas := 2 ^ dv - 1 }

set_option maxHeartbeats 1000000 in
/-- **THE LEAF.**  The `resource` line indexes bits by `j`, the CIRCUIT by `W − 1 − j`;
`Finset.sum_range_reflect` is the whole of the reconciliation. -/
theorem qrom_leaf_cost {aenv : ArrEnv} (tb : Nat → Nat)
    (hT : aenv.find? (fun p => p.1 == "T") = some ("T", tb))
    (Wv base tOff f : Nat) (eenv lenv : VarEnv) (ab nb pb ps sl ss ct cb : Nat) :
    (elabAt geGadgets aenv (f + 12) eenv (qromSub 0 Wv ab nb pb ps sl ss ct base tOff cb)).costN?
        0 lenv aenv
      = some (qromCost Wv tOff tb base 0) := by
  simp only [qromSub]
  rw [show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_ite,
      show (GPred.nonzero (GExpr.lit 0)).eval eenv aenv = false from rfl]
  simp only [Bool.false_eq_true, if_false]
  rw [show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hcell : ∀ k, (elabAt geGadgets aenv (f + 10)
      (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
      (Circ.ite (GPred.testBit (GExpr.idx "T" (GExpr.add (.lit tOff) (.lit base)))
                  (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j")))
        (Circ.CX (.lit ct)
          (posE (.lit pb) (.lit ss) (.lit ps) (.lit sl)
            (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j"))))
        Circ.skip)).costN? 0 lenv aenv
      = some ({ cliff := if (tb (tOff + base)).testBit (Wv - 1 - k) then 1 else 0 } : Cost) := by
    intro k
    rw [show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_ite]
    have hp : (GPred.testBit (GExpr.idx "T" (GExpr.add (.lit tOff) (.lit base)))
                (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j"))).eval
        (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = (tb (tOff + base)).testBit (Wv - 1 - k) := by
      simp [GPred.eval, nexpr_eval, hT]
    rw [hp]
    by_cases hb : (tb (tOff + base)).testBit (Wv - 1 - k) = true
    · rw [if_pos hb]; simp only [hb, if_true]; rfl
    · rw [if_neg hb]; simp only [hb, Bool.false_eq_true, if_false]; rfl
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
    (fun k => ({ cliff := if (tb (tOff + base)).testBit (Wv - 1 - k) then 1 else 0 } : Cost))
    hcell _) ?_
  simp only [nexpr_eval, Nat.sub_zero, Option.some_inj, qromCost, qromLeafSum, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simp only [pow_zero, Nat.sub_self, Nat.mul_zero, Nat.zero_add, Finset.sum_range_one,
    Nat.add_zero, popW]
  exact Finset.sum_range_reflect (fun j => if (tb (tOff + base)).testBit j then 1 else 0) Wv

set_option maxHeartbeats 1000000 in
/-- **THE INTERNAL NODE**, at ABSTRACT sub-call costs.  The fuel offsets `+10` and `+8` are the
measured positions of the two recursive calls inside the body; every other summand is `rfl`. -/
theorem qrom_node_cost {aenv : ArrEnv} (h : Nat) (eenv lenv : VarEnv)
    (dv Wv ab nb pb ps sl ss ct bs tf cb : Nat) (hdv : dv ≠ 0) (c1 c2 : Cost)
    (hc1 : (elabAt geGadgets aenv (h + 10) eenv
        (Circ.call "unaryQROMSegCoh"
          [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
           .lit ss, wm1 (.lit nb) (.lit dv),
           GExpr.add (.lit bs) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))),
           .lit tf, .lit cb] (MapExpr.gen (GExpr.var "#i")))).costN? 0 lenv aenv = some c1)
    (hc2 : (elabAt geGadgets aenv (h + 8) eenv
        (Circ.call "unaryQROMSegCoh"
          [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
           .lit ss, wm1 (.lit nb) (.lit dv), .lit bs, .lit tf,
           GExpr.sub (GExpr.add (.lit cb) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))))
             (.lit 1)] (MapExpr.gen (GExpr.var "#i")))).costN? 0 lenv aenv = some c2) :
    (elabAt geGadgets aenv (h + 13) eenv
        (qromSub dv Wv ab nb pb ps sl ss ct bs tf cb)).costN? 0 lenv aenv
      = some { t := 7 + (c1.t + c2.t), toff := 1 + (c1.toff + c2.toff),
               cliff := 7 + (c1.cliff + c2.cliff), rot := c1.rot + c2.rot,
               meas := 1 + (c1.meas + c2.meas) } := by
  have hpred : (GPred.nonzero (GExpr.lit dv)).eval eenv aenv = true := by
    simp [GPred.eval, nexpr_eval, hdv]
  simp only [qromSub]
  rw [show h + 13 = h + 12 + 1 from rfl, FormalRV.QParam.elab_ite, hpred]
  simp only [if_true]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ t := 7, toff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := c1) hc1
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := c2) hc2
          (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
            (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
              (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
                (show (elabAt geGadgets aenv (h + 5) eenv
                    (Circ.cif (slotE (.lit cb) (.lit dv))
                      (Circ.H (wm1 (.lit ab) (.lit dv))
                       ⨾ Circ.CX (.lit ct) (wm1 (.lit ab) (.lit dv))
                       ⨾ Circ.H (wm1 (.lit ab) (.lit dv))
                       ⨾ Circ.X (wm1 (.lit nb) (.lit dv))))).costN? 0 lenv aenv
                  = some ({ cliff := 4 } : Cost) from rfl)))))))) ?_
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Option.some_inj, Cost.mk.injEq]
  and_intros <;> omega

/-- The leaf bases of a depth-`d+1` tree are the depth-`d` bases at `base` together with those at
`base + 2^d` — `Finset.sum_range_add` and nothing else. -/
theorem qromLeafSum_succ (Wv tOff : Nat) (tb : Nat → Nat) (base dv : Nat) :
    qromLeafSum Wv tOff tb base (dv + 1)
      = qromLeafSum Wv tOff tb base dv + qromLeafSum Wv tOff tb (base + 2 ^ dv) dv := by
  unfold qromLeafSum
  rw [show (2 : Nat) ^ (dv + 1) = 2 ^ dv + 2 ^ dv by ring, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro a _
  have he : tOff + base + (2 ^ dv + a) = tOff + (base + 2 ^ dv) + a := by omega
  rw [he]

set_option maxHeartbeats 1000000 in
/-- **THE RECURSIVE COLUMN'S CIRCUIT HALF, AT EVERY `d`.**  The fuel is `f + 6·d + 14` and
`f` is generalised inside the induction — that pair is exactly what §10.4 said could not be had. -/
theorem unaryQROM_elab_cost {aenv : ArrEnv} (tb : Nat → Nat)
    (hT : aenv.find? (fun p => p.1 == "T") = some ("T", tb)) (Wv : Nat) :
    ∀ (dv base tOff f : Nat) (eenv lenv : VarEnv)
      (dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE : GExpr)
      (m : MapExpr), m.isId = true →
      dE.eval eenv aenv = dv → WE.eval eenv aenv = Wv →
      basE.eval eenv aenv = base → offE.eval eenv aenv = tOff →
      (elabAt geGadgets aenv (f + 6 * dv + 14) eenv
          (Circ.call "unaryQROMSegCoh"
            [dE, WE, addrE, ancE, pbE, psE, slE, ssE, ctE, basE, offE, cbE] m)).costN?
          0 lenv aenv
        = some (qromCost Wv tOff tb base dv) := by
  intro dv
  induction dv with
  | zero =>
      intro base tOff f eenv lenv dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE m hm
        hd hW hb hoff
      obtain ⟨dd, hfind, _, _⟩ := unaryQROMSegCoh_defines
      have hsub := qrom_subst (aenv := aenv) eenv dE WE addrE ancE pbE psE slE ssE ctE basE offE
        cbE dd hfind
      show (elabAt geGadgets aenv (f + 13 + 1) eenv _).costN? 0 lenv aenv = _
      rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 13) eenv hfind _ hm, hsub,
          hd, hW, hb, hoff]
      exact qrom_leaf_cost tb hT Wv base tOff (f + 1) eenv lenv _ _ _ _ _ _ _ _
  | succ dv' ih =>
      intro base tOff f eenv lenv dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE m hm
        hd hW hb hoff
      obtain ⟨dd, hfind, _, _⟩ := unaryQROMSegCoh_defines
      have hsub := qrom_subst (aenv := aenv) eenv dE WE addrE ancE pbE psE slE ssE ctE basE offE
        cbE dd hfind
      show (elabAt geGadgets aenv (f + 6 * (dv' + 1) + 13 + 1) eenv _).costN? 0 lenv aenv = _
      rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 6 * (dv' + 1) + 13) eenv hfind _ hm,
          hsub, hd, hW, hb, hoff,
          show f + 6 * (dv' + 1) + 13 = (f + 6 * dv' + 6) + 13 by ring]
      have hc1 := ih (base + 2 ^ dv') tOff (f + 2) eenv lenv
        (GExpr.sub (.lit (dv' + 1)) (.lit 1)) (.lit Wv) (.lit (addrE.eval eenv aenv))
        (.lit (ancE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (psE.eval eenv aenv))
        (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
        (wm1 (.lit (ancE.eval eenv aenv)) (.lit (dv' + 1)))
        (GExpr.add (.lit base) (GExpr.pow (.lit 2) (GExpr.sub (.lit (dv' + 1)) (.lit 1))))
        (.lit tOff) (.lit (cbE.eval eenv aenv)) (MapExpr.gen (GExpr.var "#i")) rfl rfl rfl rfl rfl
      have hc2 := ih base tOff f eenv lenv
        (GExpr.sub (.lit (dv' + 1)) (.lit 1)) (.lit Wv) (.lit (addrE.eval eenv aenv))
        (.lit (ancE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (psE.eval eenv aenv))
        (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
        (wm1 (.lit (ancE.eval eenv aenv)) (.lit (dv' + 1)))
        (.lit base) (.lit tOff)
        (GExpr.sub (GExpr.add (.lit (cbE.eval eenv aenv))
          (GExpr.pow (.lit 2) (GExpr.sub (.lit (dv' + 1)) (.lit 1)))) (.lit 1))
        (MapExpr.gen (GExpr.var "#i")) rfl rfl rfl rfl rfl
      rw [show (f + 2) + 6 * dv' + 14 = (f + 6 * dv' + 6) + 10 by ring] at hc1
      rw [show f + 6 * dv' + 14 = (f + 6 * dv' + 6) + 8 by ring] at hc2
      refine Eq.trans (qrom_node_cost (f + 6 * dv' + 6) eenv lenv (dv' + 1) Wv _ _ _ _ _ _ _
        base tOff _ (by omega) _ _ hc1 hc2) ?_
      have hp : 1 ≤ 2 ^ dv' := Nat.one_le_two_pow
      have hpp : (2 : Nat) ^ (dv' + 1) = 2 ^ dv' + 2 ^ dv' := by ring
      simp only [qromCost, qromLeafSum_succ, Option.some_inj, Cost.mk.injEq, hpp]
      and_intros <;> first | trivial | omega

-- §15 — the recursive column, circuit half (2026-08-25)
#print axioms unaryQROMSegCoh_defines
#print axioms qrom_subst
#print axioms qrom_leaf_cost
#print axioms qrom_node_cost
#print axioms qromLeafSum_succ
#print axioms unaryQROM_elab_cost

/-! ### §15a THE SPEC HALF — `toffQROM` / `measQROM` / `cliffQROM`, and the ARRAY-Σ over `T`

THE CONTEXT CARRIES `arrs`, for the reason §13 spells out: `ctxOf` alone leaves `Ctx.arrs = []`,
`lookupArr` returns the constant `0`, the `Σ` collapses and the column would assert
`clifford = 7·(2^d − 1)` — a SMALLER, FALSE number that no build would flag.
`unaryQROMSegCoh_refutes_a_table_blind_cost` is the check that the `Σ` is load-bearing. -/

/-- …and at a FOUR-parameter `define`.  `cliffQROM(d, W, base, tOff)` is this file's first. -/
theorem evalF_app4_unfold (nm p1 p2 p3 p4 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4], body := bd }))
    (F : Nat) (c : Ctx) (A B C D : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

noncomputable def geCtxQ (dim dv Wv base tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("d", dv), ("W", Wv), ("base", base), ("tOff", tOff)] with
    arrs := [("T", fun j => ((tb j : ℕ) : ℂ))] }

theorem geCtxQ_vars (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("d", ((dv : ℕ) : ℂ)), ("W", ((Wv : ℕ) : ℂ)),
       ("base", ((base : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ))] := rfl

theorem lookQ_d (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "d" = ((dv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem lookQ_W (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "W" = ((Wv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem lookQ_base (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "base" = ((base : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem lookQ_tOff (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem geCtxQ_lookupT (dim dv Wv base tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupArr "T" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxQ]

theorem toffQROM_lookup :
    geDefs.find? (fun p => p.1 == "toffQROM")
      = some ("toffQROM",
              { params := ["d"], body := SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1) }) := rfl

theorem measQROM_lookup :
    geDefs.find? (fun p => p.1 == "measQROM")
      = some ("measQROM",
              { params := ["d"], body := SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1) }) := rfl

theorem cliffQROM_lookup :
    geDefs.find? (fun p => p.1 == "cliffQROM")
      = some ("cliffQROM",
              { params := ["d", "W", "base", "tOff"],
                body := SExpr.add
                  (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1)))
                  (.sum "a" (.pow (.lit 2) (.var "d"))
                    (.sum "j" (.var "W")
                      (.app "bit"
                        [.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a")),
                         .var "j"]))) }) := rfl

theorem unaryQROMSegCoh_resource_is_the_parse :
    geQROMReq.resource =
      [ (ResKey.toffoli, .app "toffQROM" [.var "d"])
      , (ResKey.t, .mul (.lit 7) (.app "toffQROM" [.var "d"]))
      , (ResKey.clifford,
         .app "cliffQROM" [.var "d", .var "W", .var "base", .var "tOff"])
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measQROM" [.var "d"]) ] := rfl

theorem toffQROM_value (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF geDefs 64 (geCtxQ dim dv Wv base tOff tb) (SExpr.app "toffQROM" [.var "d"])
      = (((2 ^ dv - 1 : Nat)) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "toffQROM" "d" _ toffQROM_lookup 63
        (geCtxQ dim dv Wv base tOff tb) (.var "d")]
  rw [evalF_var_any, lookQ_d]
  set c1 : Ctx := { geCtxQ dim dv Wv base tOff tb with
    vars := ("d", ((dv : Nat) : ℂ)) :: (geCtxQ dim dv Wv base tOff tb).vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs 63 c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_var geDefs 63 c1 "d" dv l1) (evalF_lit_any geDefs 63 c1 1)

theorem measQROM_value (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF geDefs 64 (geCtxQ dim dv Wv base tOff tb) (SExpr.app "measQROM" [.var "d"])
      = (((2 ^ dv - 1 : Nat)) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "measQROM" "d" _ measQROM_lookup 63
        (geCtxQ dim dv Wv base tOff tb) (.var "d")]
  rw [evalF_var_any, lookQ_d]
  set c1 : Ctx := { geCtxQ dim dv Wv base tOff tb with
    vars := ("d", ((dv : Nat) : ℂ)) :: (geCtxQ dim dv Wv base tOff tb).vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs 63 c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_var geDefs 63 c1 "d" dv l1) (evalF_lit_any geDefs 63 c1 1)

set_option maxHeartbeats 1000000 in
/-- **THE ARRAY-Σ, TWO LEVELS DEEP, OVER A `T` READ.**  Same recipe as §13's `czMasked_value`;
the extra `.app` level and the three-term index `tOff + base + a` are the only differences. -/
theorem cliffQROM_value (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF geDefs 64 (geCtxQ dim dv Wv base tOff tb)
        (SExpr.app "cliffQROM" [.var "d", .var "W", .var "base", .var "tOff"])
      = ((7 * (2 ^ dv - 1) + qromLeafSum Wv tOff tb base dv : Nat) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app4_unfold "cliffQROM" "d" "W" "base" "tOff" _ cliffQROM_lookup 63
        (geCtxQ dim dv Wv base tOff tb) (.var "d") (.var "W") (.var "base") (.var "tOff")]
  rw [evalF_var_any, evalF_var_any, evalF_var_any, evalF_var_any,
      lookQ_d, lookQ_W, lookQ_base, lookQ_tOff]
  set c1 : Ctx := { geCtxQ dim dv Wv base tOff tb with
    vars := ("d", ((dv : Nat) : ℂ)) :: ("W", ((Wv : Nat) : ℂ)) :: ("base", ((base : Nat) : ℂ))
              :: ("tOff", ((tOff : Nat) : ℂ)) :: (geCtxQ dim dv Wv base tOff tb).vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "W" = ((Wv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "base" = ((base : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "tOff" = ((tOff : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "T" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact geCtxQ_lookupT dim dv Wv base tOff tb j
  have hleft : SExpr.evalF geDefs 63 c1 (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1)))
      = ((7 * (2 ^ dv - 1) : Nat) : ℂ) :=
    evalF_mul_nat geDefs 63 c1 _ _ 7 (2 ^ dv - 1) (evalF_lit_any geDefs 63 c1 7)
      (evalF_sub_nat geDefs 63 c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
        (evalF_pow_two_var geDefs 63 c1 "d" dv l1) (evalF_lit_any geDefs 63 c1 1))
  have hright : SExpr.evalF geDefs 63 c1
      (.sum "a" (.pow (.lit 2) (.var "d"))
        (.sum "j" (.var "W")
          (.app "bit" [.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a")), .var "j"])))
      = ((qromLeafSum Wv tOff tb base dv : Nat) : ℂ) := by
    refine (evalF_sum_nat geDefs 63 c1 "a" (.pow (.lit 2) (.var "d")) _ (2 ^ dv)
        (fun a => popW Wv (tb (tOff + base + a))) ?_ ?_).trans ?_
    · rw [evalF_pow_two_var geDefs 63 c1 "d" dv l1]
      simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro a _
      set c2 : Ctx := c1.withVar "a" ((a : ℕ) : ℂ) with hc2
      have m2 : c2.lookupVar "W" = ((Wv : Nat) : ℂ) := by
        have h : c2.lookupVar "W" = c1.lookupVar "W" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l2]
      have m3 : c2.lookupVar "base" = ((base : Nat) : ℂ) := by
        have h : c2.lookupVar "base" = c1.lookupVar "base" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l3]
      have m4 : c2.lookupVar "tOff" = ((tOff : Nat) : ℂ) := by
        have h : c2.lookupVar "tOff" = c1.lookupVar "tOff" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l4]
      have ma : c2.lookupVar "a" = ((a : ℕ) : ℂ) := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have marr : ∀ i, c2.lookupArr "T" i = ((tb i : ℕ) : ℂ) := by
        intro i; rw [hc2]; show c1.lookupArr "T" i = _; exact larr i
      refine (evalF_sum_nat geDefs 63 c2 "j" (.var "W") _ Wv
          (fun j => if (tb (tOff + base + a)).testBit j then 1 else 0) ?_ ?_).trans ?_
      · rw [evalF_var_any, m2]
        simp only [toN, toI_natCast, Int.toNat_natCast]
      · intro i _
        set c3 : Ctx := c2.withVar "j" ((i : ℕ) : ℂ) with hc3
        have n3 : c3.lookupVar "j" = ((i : ℕ) : ℂ) := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        have nT : c3.lookupVar "tOff" = ((tOff : Nat) : ℂ) := by
          have h : c3.lookupVar "tOff" = c2.lookupVar "tOff" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, m4]
        have nB : c3.lookupVar "base" = ((base : Nat) : ℂ) := by
          have h : c3.lookupVar "base" = c2.lookupVar "base" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, m3]
        have nA : c3.lookupVar "a" = ((a : ℕ) : ℂ) := by
          have h : c3.lookupVar "a" = c2.lookupVar "a" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, ma]
        have narr : ∀ u, c3.lookupArr "T" u = ((tb u : ℕ) : ℂ) := by
          intro u; rw [hc3]; show c2.lookupArr "T" u = _; exact marr u
        refine evalF_bit_call 62 c3 _ _ (tb (tOff + base + a)) i ?_ ?_
        · rw [evalF_idx_any]
          have hidx : SExpr.evalF geDefs 62 c3 (.add (.add (.var "tOff") (.var "base")) (.var "a"))
              = ((tOff + base + a : ℕ) : ℂ) :=
            evalF_add_nat geDefs 62 c3 _ _ (tOff + base) a
              (evalF_add_nat geDefs 62 c3 _ _ tOff base
                (by rw [evalF_var_any]; exact nT) (by rw [evalF_var_any]; exact nB))
              (by rw [evalF_var_any]; exact nA)
          rw [hidx]
          simp only [toN, toI_natCast, Int.toNat_natCast]
          exact narr (tOff + base + a)
        · rw [evalF_var_any]; exact n3
      · rw [list_map_sum_range]; rfl
    · rw [list_map_sum_range]; rfl
  exact evalF_add_nat geDefs 63 c1 _ _ (7 * (2 ^ dv - 1)) (qromLeafSum Wv tOff tb base dv)
    hleft hright

/-- **`unaryQROMSegCoh`'s `resource` COLUMN HOLDS.**  All FIVE declared keys are among the five
`specCostOK` constrains, so — unlike `gRunwayAdd` — nothing here reads as `True`. -/
theorem unaryQROMSegCoh_R_count_parsed (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    specCostOK geQROMReq geDefs 64 (geCtxQ dim dv Wv base tOff tb)
      (qromCost Wv tOff tb base dv) := by
  intro key val hmem
  rw [unaryQROMSegCoh_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 2 ^ dv - 1) (toffQROM_value dim dv Wv base tOff tb)
  · refine toI_of_natCast_eq (m := 7 * (2 ^ dv - 1)) ?_
    rw [evalF_mul', evalF_lit', toffQROM_value dim dv Wv base tOff tb]
    show _ = ((7 * (2 ^ dv - 1) : Nat) : ℂ)
    push_cast; ring
  · exact toI_of_natCast_eq (m := 7 * (2 ^ dv - 1) + qromLeafSum Wv tOff tb base dv)
      (cliffQROM_value dim dv Wv base tOff tb)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 2 ^ dv - 1) (measQROM_value dim dv Wv base tOff tb)

/-! ### §15b THE COLUMN, WELDED -/

/-- **`unaryQROMSegCoh`'s COLUMN, AT EVERY RECURSION DEPTH.**  The fuel is `off + 6·d + 14`,
not a numeral: a recursive unit's elaboration cost is a FUNCTION of its depth and the `SpecCost`
statement says so. -/
theorem unaryQROMSegCoh_R_count_parsed_holds (dim dv Wv base tOff : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hd : dE.eval env [("T", tb)] = dv) (hW : WE.eval env [("T", tb)] = Wv)
    (hb : basE.eval env [("T", tb)] = base) (ho : offE.eval env [("T", tb)] = tOff) :
    SpecCost env [("T", tb)]
      (elabAt geGadgets [("T", tb)] (off + 6 * dv + 14) env
        (Circ.call "unaryQROMSegCoh"
          [dE, WE, addrE, ancE, pbE, psE, slE, ssE, ctE, basE, offE, cbE] m))
      geQROMReq geDefs 64 (geCtxQ dim dv Wv base tOff tb) :=
  Meaning.SpecCost.intro
    (unaryQROM_elab_cost tb rfl Wv dv base tOff off env env
      dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE m hm hd hW hb ho)
    (unaryQROMSegCoh_R_count_parsed dim dv Wv base tOff tb)

/-! ### §15c ANTI-VACUITY AND THE NEGATIVE CONTROLS

The witness table is `fun j => (7·j + 3) % 8`, which is NOT bit-symmetric — so the
`W − 1 − j` / `j` reconciliation of §15's leaf is doing work rather than holding by accident. -/

/-- A depth-2 QROM over a 3-bit window at table offset 5: `{ t := 21, toff := 3, cliff := 28,
meas := 3 }`, computed by the elaborator off the artifact. -/
theorem unaryQROMSegCoh_circuit_costs_three_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8)] 40 []
        (Circ.call "unaryQROMSegCoh"
          [.lit 2, .lit 3, .lit 0, .lit 4, .lit 20, .lit 1, .lit 2, .lit 3, .lit 30, .lit 5,
           .lit 0, .lit 0] MapExpr.idM))
      = some { t := 21, toff := 3, cliff := 28, meas := 3 } := rfl

theorem unaryQROMSegCoh_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8)] (0 + 6 * 2 + 14) []
        (Circ.call "unaryQROMSegCoh"
          [.lit 2, .lit 3, .lit 0, .lit 4, .lit 20, .lit 1, .lit 2, .lit 3, .lit 30, .lit 5,
           .lit 0, .lit 0] MapExpr.idM))
      geQROMReq geDefs 64 (geCtxQ 64 2 3 5 0 (fun j => (7 * j + 3) % 8)) :=
  unaryQROMSegCoh_R_count_parsed_holds 64 2 3 5 0 (fun j => (7 * j + 3) % 8) [] 0
    (.lit 2) (.lit 3) (.lit 0) (.lit 4) (.lit 20) (.lit 1) (.lit 2) (.lit 3) (.lit 30) (.lit 5)
    (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl

/-- **AT ZERO FUEL THE CALL SURVIVES AND `Circ.cost?` REFUSES.**  This is what makes the `∃`
inside `SpecCost` load-bearing on THIS unit's own subject term. -/
theorem unaryQROMSegCoh_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8)] 0 env
        (Circ.call "unaryQROMSegCoh"
          [.lit 2, .lit 3, .lit 0, .lit 4, .lit 20, .lit 1, .lit 2, .lit 3, .lit 30, .lit 5,
           .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- **A TABLE-BLIND COST IS REFUTED BY THIS VERY COLUMN.**  Had `geCtxQ` been `ctxOf` alone, the
`Σ` would have read every `T[…]` as `0` and the `clifford` key would have come out
`7·(2^d − 1)` — which this says is FALSE whenever the table has a set bit in the window. -/
theorem unaryQROMSegCoh_refutes_a_table_blind_cost (dim dv Wv base tOff : Nat) (tb : Nat → Nat)
    (hnz : qromLeafSum Wv tOff tb base dv ≠ 0) :
    ¬ specCostOK geQROMReq geDefs 64 (geCtxQ dim dv Wv base tOff tb)
        { qromCost Wv tOff tb base dv with cliff := 7 * (2 ^ dv - 1) } := by
  intro h
  have hgood := unaryQROMSegCoh_R_count_parsed dim dv Wv base tOff tb
  have hmem : (ResKey.clifford,
      (SExpr.app "cliffQROM" [.var "d", .var "W", .var "base", .var "tOff"]))
        ∈ geQROMReq.resource := by
    rw [unaryQROMSegCoh_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [qromCost] at h2
  omega

-- §15a/b/c — the recursive column, spec half and weld (2026-08-25)
#print axioms evalF_app4_unfold
#print axioms toffQROM_value
#print axioms measQROM_value
#print axioms cliffQROM_value
#print axioms unaryQROMSegCoh_resource_is_the_parse
#print axioms unaryQROMSegCoh_R_count_parsed
#print axioms unaryQROMSegCoh_R_count_parsed_holds
#print axioms unaryQROMSegCoh_column_is_satisfiable
#print axioms unaryQROMSegCoh_circuit_costs_three_toffoli
#print axioms unaryQROMSegCoh_unelaborated_call_refuses_to_price
#print axioms unaryQROMSegCoh_refutes_a_table_blind_cost

end FormalRV.Audit.GidneyEkera2021.ResourceProof
