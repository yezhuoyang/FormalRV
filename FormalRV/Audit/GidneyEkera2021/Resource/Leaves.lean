/-
  FormalRV.Audit.GidneyEkera2021.Resource.Leaves — §5-§7: **THE FOUR LEAF COLUMNS, WELDED, AND
  THEIR NEGATIVE CONTROLS.**

  `hadamards`, `holdCtrl`, `copyWindowTo`, `gExpAllMeasure`: the spec half (§5), the weld onto the
  ELABORATED call (§6, with its `*_defines` pins, pricing lemmas, columns and anti-vacuity
  witnesses), and the `Circ.cost?`-refuses-an-un-inlined-call controls (§7).

  Split out of `GidneyEkera2021/ResourceProof.lean` on 2026-08-26; content byte-identical.

  ⚠ THE ANTI-VACUITY WITNESSES AND THE NEGATIVE CONTROLS STAY WITH THEIR COLUMNS, deliberately.
  `specCostOK` is NOT conditioned on `requires`, so a column can be true and say nothing; the
  witness that excludes that is only readable beside the statement it guards.
-/
import FormalRV.Audit.GidneyEkera2021.Resource.Bindings

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- ⚠ `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is OFF above.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §5 ★★★★★ THE SPEC HALF — the parsed `resource` block HOLDS of the cost -/

/-- ★★★★ **`hadamards`'s `resource` COLUMN HOLDS.** -/
theorem hadamards_R_count_parsed (dim n : Nat) :
    specCostOK geHadamardsReq geDefs 64 (geCtx dim n) (hadamardsCost n) := by
  intro key val hmem
  rw [hadamards_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, hadamardsCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · trivial   -- depth  : not constrained by `specCostOK`
  · trivial   -- width  : ditto
  · trivial   -- ops    : ditto
  · trivial   -- qubits : ditto

/-- ★★★ **`holdCtrl`'s `resource` COLUMN HOLDS.**  Every entry is a literal, so this one says only
that a single `X` is one Clifford — but it says it about the ARTIFACT's line, and §6 welds it to the
elaborated call, which is the part that could have been false. -/
theorem holdCtrl_R_count_parsed (dim n : Nat) :
    specCostOK geHoldCtrlReq geDefs 64 (geCtx dim n) holdCtrlCost := by
  intro key val hmem
  rw [holdCtrl_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', holdCtrlCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', holdCtrlCost])
  · exact toI_of_natCast_eq (m := 1) (by simp [evalF_lit', holdCtrlCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', holdCtrlCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', holdCtrlCost])
  · trivial
  · trivial
  · trivial
  · trivial

/-- ★★★ **`copyWindowTo`'s `resource` COLUMN HOLDS.**  ⚠ EIGHT entries — this block declares no
`qubits` key, and the chain length is measured off the parse, not assumed. -/
theorem copyWindowTo_R_count_parsed (dim w : Nat) :
    specCostOK geCopyWindowReq geDefs 64 (geCtxW dim w) (copyWindowCost w) := by
  intro key val hmem
  rw [copyWindowTo_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', copyWindowCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', copyWindowCost])
  · exact toI_of_natCast_eq (m := w) (by simp only [evalF_var', look_w, copyWindowCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', copyWindowCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', copyWindowCost])
  · trivial
  · trivial
  · trivial

/-- ★★★★ **`gExpAllMeasure`'s `resource` COLUMN HOLDS — AND IT IS THE ONE MEASURING COLUMN HERE.**
Two non-trivial keys (`clifford = 2·numMults·wExp`, `meas = numMults·wExp`) over TWO free names, so
unlike the three above it is not a single-variable identity. -/
theorem gExpAllMeasure_R_count_parsed (dim nm we : Nat) :
    specCostOK geExpMeasReq geDefs 64 (geCtx2 dim nm we) (expMeasCost (nm * we)) := by
  intro key val hmem
  rw [gExpAllMeasure_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', expMeasCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', expMeasCost])
  · refine toI_of_natCast_eq (m := 2 * (nm * we)) ?_
    simp only [evalF_mul', evalF_var', evalF_lit', look_numMults, look_wExp, expMeasCost]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', expMeasCost])
  · refine toI_of_natCast_eq (m := nm * we) ?_
    simp only [evalF_mul', evalF_var', look_numMults, look_wExp, expMeasCost]
    push_cast; ring
  · trivial   -- ops : not constrained by `specCostOK`

/-! ## §6 ★★★★★★ **THE WELD — THE SUBJECT IS THE ELABORATED CALL, NOT A LOOK-ALIKE**

⚠⚠⚠ **`FormalRV.Examples.MeasAdder.Gadgets.lean` §7 IS A RETRACTION** of exactly the mistake this section avoids: a
genuine `SpecCost` proved for a HAND-BUILT `⨾`-composite and advertised as a gadget's column.  The
refutation turned on FUEL — the fuel triple the hand-built term used cannot arise from any
elaboration of the gadget.

★ So the subject of every `SpecCost` below is literally

    `elabAt geGadgets [] (off + 3) env (Circ.call "<name>" [args] m)`

— the parse of `60_GE2021.prog`, the gadget's own NAME, and `elabAt`'s own call rule.  The body is
reached by `FormalRV.QParam.elab_call_idM` applied to a `*_defines` pin that is `rfl` against the
parse, so a `.prog` edit that changes a loop moves these lines rather than leaving them true about a
stale circuit.

## ★ THE FUEL

`elabAt` spends one unit per peel.  `hadamards` / `copyWindowTo` are two-level
(`call` → `forRange` → leaf), so `off + 3`; `holdCtrl` is one-level (`call` → `X`), so `off + 2`.
`off` stays free, which is what lets these feed `SpecCost.seq` at whatever a caller's peels leave.

⚠ `gExpAllMeasure` needs `off + 6`, and the number is MEASURED, not assumed.  Its loop CELL is
`seq (measure …) (cif … (seq CX X))` — four constructors deep — and `elab_seq`/`elab_cif` are
homomorphisms from fuel `f+1` to fuel `f`, so a cell reached at fuel `f+1` leaves `elabAt f` stuck
at a SYMBOLIC `f` and the per-trip `rfl` does not close.  `call` (1) + `forRange` (1) + cell (4) = 6.
This is `elabat-fuel-must-be-a-numeral` in its composite form. -/

/-! ### §6a THE `*_defines` PINS — `rfl` AGAINST `geGadgets` -/

theorem hadamards_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "hadamards" = some d
      ∧ d.params = ["base", "n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.H (GExpr.add (.var "base") (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem holdCtrl_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "holdCtrl" = some d
      ∧ d.params = ["ctrl"]
      ∧ d.body = Circ.X (.var "ctrl") :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ `yBase + j*w + i` really does parse LEFT-associated as `(yBase + (j*w)) + i`, and a
hand-written `yBase + (j*w + i)` would not close by `rfl`.  Measured, not guessed. -/
theorem copyWindowTo_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "copyWindowTo" = some d
      ∧ d.params = ["w", "yBase", "j", "addrBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "w")
            (Circ.CX (GExpr.add (GExpr.add (.var "yBase")
                                           (GExpr.mul (.var "j") (.var "w")))
                                (.var "i"))
                     (GExpr.add (.var "addrBase") (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ The one MEASURING body proved here.  Its cell is `seq (measure …) (cif … (seq CX X))` — the
`cif` is what makes the Clifford entry `2` per trip rather than `0`. -/
theorem gExpAllMeasure_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gExpAllMeasure" = some d
      ∧ d.params = ["wExp", "expWire", "recBase", "numMults", "cb"]
      ∧ d.body =
          Circ.forRange "g" (.lit 0) (GExpr.mul (.var "numMults") (.var "wExp"))
            (Circ.seq
              (Circ.measure (GExpr.add (.var "expWire") (.var "g"))
                            (GExpr.add (.var "cb") (.var "g")))
              (Circ.cif (GExpr.add (.var "cb") (.var "g"))
                (Circ.seq
                  (Circ.CX (GExpr.add (.var "expWire") (.var "g"))
                           (GExpr.add (.var "recBase") (.var "g")))
                  (Circ.X (GExpr.add (.var "expWire") (.var "g")))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §6b THE PRICING LEMMAS — on the ELABORATED CALL

★ Only the SIZE arguments are constrained.  That is measured content, not laxity: `Circ.costN?`
prices by CONSTRUCTOR and never by wire index, so the placement arguments cannot move the vector.
A hypothesis pinning them would have hidden that. -/

theorem hadamards_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (baseE nE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 3) eenv
        (Circ.call "hadamards" [baseE, nE] m)).costN? 0 lenv aenv
      = some (hadamardsCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := hadamards_defines
  show (elabAt geGadgets aenv (f + 2 + 1) eenv
    (Circ.call "hadamards" [baseE, nE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 2) eenv hfind
        [baseE, nE] hm, hparams, hbody, show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt geGadgets aenv (f + 1) (("i", (0 : Nat) + k) :: eenv)
        (Circ.H (GExpr.add (.lit (baseE.eval eenv aenv)) (.var "i"))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, hadamardsCost, Cost.mk.injEq]
  and_intros <;> omega

theorem holdCtrl_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (ctrlE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt geGadgets aenv (f + 2) eenv
        (Circ.call "holdCtrl" [ctrlE] m)).costN? 0 lenv aenv
      = some holdCtrlCost := by
  obtain ⟨d, hfind, hparams, hbody⟩ := holdCtrl_defines
  show (elabAt geGadgets aenv (f + 1 + 1) eenv
    (Circ.call "holdCtrl" [ctrlE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 1) eenv hfind [ctrlE] hm,
      hparams, hbody]
  rfl

theorem copyWindowTo_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE yBaseE jE addrBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (wv : Nat)
    (hwE : wE.eval eenv aenv = wv) :
    (elabAt geGadgets aenv (f + 3) eenv
        (Circ.call "copyWindowTo" [wE, yBaseE, jE, addrBaseE] m)).costN? 0 lenv aenv
      = some (copyWindowCost wv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := copyWindowTo_defines
  show (elabAt geGadgets aenv (f + 2 + 1) eenv
    (Circ.call "copyWindowTo" [wE, yBaseE, jE, addrBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 2) eenv hfind
        [wE, yBaseE, jE, addrBaseE] hm, hparams, hbody, show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt geGadgets aenv (f + 1) (("i", (0 : Nat) + k) :: eenv)
        (Circ.CX (GExpr.add (GExpr.add (.lit (yBaseE.eval eenv aenv))
                                       (GExpr.mul (.lit (jE.eval eenv aenv))
                                                  (.lit (wE.eval eenv aenv))))
                            (.var "i"))
                 (GExpr.add (.lit (addrBaseE.eval eenv aenv)) (.var "i"))))
      (wE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hwE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, copyWindowCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★★★ **THE MEASURING COLUMN, ON THE ELABORATED CALL.**  ⚠ The `(fun k => rfl)` here is doing
more work than in the three loops above: it says the cell `measure ; cif (CX ; X)` prices to
`{ cliff := 2, meas := 1 }` at EVERY trip index, i.e. that neither the record slot `cb + g` nor the
wire `expWire + g` moves the tally.  That is true because `Circ.costN?` reads the constructor, and
it is the reason a per-trip record allocator cannot be checked by a cost column. -/
theorem gExpAllMeasure_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wExpE expWireE recBaseE numMultsE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (M : Nat)
    (hM : numMultsE.eval eenv aenv * wExpE.eval eenv aenv = M) :
    (elabAt geGadgets aenv (f + 6) eenv
        (Circ.call "gExpAllMeasure" [wExpE, expWireE, recBaseE, numMultsE, cbE] m)).costN? 0
        lenv aenv
      = some (expMeasCost M) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gExpAllMeasure_defines
  show (elabAt geGadgets aenv (f + 5 + 1) eenv
    (Circ.call "gExpAllMeasure" [wExpE, expWireE, recBaseE, numMultsE, cbE] m)).costN? 0
      lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 5) eenv hfind
        [wExpE, expWireE, recBaseE, numMultsE, cbE] hm, hparams, hbody,
      show f + 5 = f + 4 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt geGadgets aenv (f + 4) (("g", (0 : Nat) + k) :: eenv)
        (Circ.seq
          (Circ.measure (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "g"))
                        (GExpr.add (.lit (cbE.eval eenv aenv)) (.var "g")))
          (Circ.cif (GExpr.add (.lit (cbE.eval eenv aenv)) (.var "g"))
            (Circ.seq
              (Circ.CX (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "g"))
                       (GExpr.add (.lit (recBaseE.eval eenv aenv)) (.var "g")))
              (Circ.X (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "g")))))))
      (numMultsE.eval eenv aenv * wExpE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hM]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 2, meas := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, expMeasCost, Cost.mk.injEq]
  and_intros <;> omega

/-! ### §6c ★★★★★★ THE COLUMNS, WELDED

`SpecCost.intro (hprice) (hblock)` — §6b supplies `hprice` about the ELABORATED CALL, §5 supplies
`hblock` about the PARSED BLOCK, and neither is restated.  `Circ.cost? env aenv c` is
`c.costN? 0 env aenv` by `rfl`, which is why §6b applies directly.

⚠⚠ The `∃` is DISCHARGED, not assumed: `Circ.cost?` is `none` on any surviving `.call`, so a `some`
here says **no `.call` survived the elaboration**.  ⚠ AND THAT IS ALL IT SAYS — it is not a witness
of complete inlining; §7 measures that separately. -/

theorem hadamards_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (baseE nE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt geGadgets [] (off + 3) env (Circ.call "hadamards" [baseE, nE] m))
      geHadamardsReq geDefs 64 (geCtx dim n) :=
  Meaning.SpecCost.intro
    (hadamards_elab_cost env env off baseE nE m hm n hnE)
    (hadamards_R_count_parsed dim n)

theorem holdCtrl_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (ctrlE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    SpecCost env []
      (elabAt geGadgets [] (off + 2) env (Circ.call "holdCtrl" [ctrlE] m))
      geHoldCtrlReq geDefs 64 (geCtx dim n) :=
  Meaning.SpecCost.intro
    (holdCtrl_elab_cost env env off ctrlE m hm)
    (holdCtrl_R_count_parsed dim n)

theorem copyWindowTo_R_count_parsed_holds (dim w : Nat) (env : VarEnv) (off : Nat)
    (wE yBaseE jE addrBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hwE : wE.eval env [] = w) :
    SpecCost env []
      (elabAt geGadgets [] (off + 3) env
        (Circ.call "copyWindowTo" [wE, yBaseE, jE, addrBaseE] m))
      geCopyWindowReq geDefs 64 (geCtxW dim w) :=
  Meaning.SpecCost.intro
    (copyWindowTo_elab_cost env env off wE yBaseE jE addrBaseE m hm w hwE)
    (copyWindowTo_R_count_parsed dim w)

theorem gExpAllMeasure_R_count_parsed_holds (dim nm we : Nat) (env : VarEnv) (off : Nat)
    (wExpE expWireE recBaseE numMultsE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hM : numMultsE.eval env [] * wExpE.eval env [] = nm * we) :
    SpecCost env []
      (elabAt geGadgets [] (off + 6) env
        (Circ.call "gExpAllMeasure" [wExpE, expWireE, recBaseE, numMultsE, cbE] m))
      geExpMeasReq geDefs 64 (geCtx2 dim nm we) :=
  Meaning.SpecCost.intro
    (gExpAllMeasure_elab_cost env env off wExpE expWireE recBaseE numMultsE cbE m hm (nm * we) hM)
    (gExpAllMeasure_R_count_parsed dim nm we)

/-! ### §6d ⚠ ANTI-VACUITY — THE HYPOTHESES HAVE INHABITANTS, AT NONZERO POINTS

Every theorem in §6c is hypothesised on `hm : m.isId = true` plus a size equation.  Had either been
unsatisfiable the columns would be vacuous with the build green
(`unsatisfiable-hypothesis-passes-every-gate`).  The lines below instantiate them at concrete,
NONZERO points, so the welds are known to have inhabitants rather than merely types. -/

theorem hadamards_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt geGadgets [] (0 + 3) [("n", 5)]
        (Circ.call "hadamards" [.lit 7, .var "n"] MapExpr.idM))
      geHadamardsReq geDefs 64 (geCtx 64 5) :=
  hadamards_R_count_parsed_holds 64 5 [("n", 5)] 0 (.lit 7) (.var "n") MapExpr.idM rfl rfl

theorem holdCtrl_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt geGadgets [] (0 + 2) [("n", 5)] (Circ.call "holdCtrl" [.lit 40] MapExpr.idM))
      geHoldCtrlReq geDefs 64 (geCtx 64 5) :=
  holdCtrl_R_count_parsed_holds 64 5 [("n", 5)] 0 (.lit 40) MapExpr.idM rfl

/-- ⚠ The wire arguments are chosen so `copyWindowTo`'s own `requires` is ADMISSIBLE at this point:
`copySrc(w, yBase, j, i) = yBase + j*w + i` runs over `{5,…,9}` at `yBase = 0, j = 1, w = 5`, and
`copyTgt(addrBase, i) = addrBase + i` over `{40,…,44}` — disjoint, as the precondition demands.
`specCostOK` never reads `requires` and the cost walk is index-blind, so this does not change what
is proved; it stops a reader taking the witness as evidence of a meaningless instantiation. -/
theorem copyWindowTo_column_is_satisfiable :
    SpecCost [("w", 5)] []
      (elabAt geGadgets [] (0 + 3) [("w", 5)]
        (Circ.call "copyWindowTo" [.var "w", .lit 0, .lit 1, .lit 40] MapExpr.idM))
      geCopyWindowReq geDefs 64 (geCtxW 64 5) :=
  copyWindowTo_R_count_parsed_holds 64 5 [("w", 5)] 0 (.var "w") (.lit 0) (.lit 1) (.lit 40)
    MapExpr.idM rfl rfl

theorem gExpAllMeasure_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 6) []
        (Circ.call "gExpAllMeasure" [.lit 3, .lit 0, .lit 50, .lit 4, .lit 16] MapExpr.idM))
      geExpMeasReq geDefs 64 (geCtx2 64 4 3) :=
  gExpAllMeasure_R_count_parsed_holds 64 4 3 [] 0 (.lit 3) (.lit 0) (.lit 50) (.lit 4) (.lit 16)
    MapExpr.idM rfl rfl

/-! ## §7 ⚠⚠ THE NEGATIVE CONTROLS — `Circ.cost?` REALLY DOES REFUSE AN UN-INLINED CALL

★ The header says the `∃` in `SpecCost` is load-bearing because `Circ.cost?` is `none` on a
surviving `.call`.  That is asserted all over the tree; here it is CHECKED, on this file's own
subject terms.  At fuel `0` the elaborator leaves the call standing and the walk refuses — so §6c is
evidence that no `.call` survives, not a consequence of an easy definition. -/

theorem hadamards_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt geGadgets [] 0 env (Circ.call "hadamards" [.lit 7, .lit 5] MapExpr.idM))
      = none := rfl

theorem copyWindowTo_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt geGadgets [] 0 env
        (Circ.call "copyWindowTo" [.lit 5, .lit 0, .lit 1, .lit 40] MapExpr.idM))
      = none := rfl

theorem gExpAllMeasure_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt geGadgets [] 0 env
        (Circ.call "gExpAllMeasure" [.lit 3, .lit 0, .lit 50, .lit 4, .lit 0] MapExpr.idM))
      = none := rfl

end FormalRV.Audit.GidneyEkera2021.ResourceProof

-- reparse-2026-08-29
