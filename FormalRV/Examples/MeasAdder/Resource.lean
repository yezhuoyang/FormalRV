/-
  FormalRV.Examples.MeasAdder.Resource — THE RESOURCE COLUMN OF `FormalRV/QParamSpec/MeasAdder.lean`.

  Targets FOUR of the ten hypotheses of `measAdderSpec`: `hR`, `hRsame`, `hRspace`, `hRdepth`.

  ⚠ THE `R` PATH IS INDEPENDENT.  No PROOF below mentions `BaseCom`, `c_eval`, `pureOf`, `proj` or
  a matrix — the two-path discipline of `FormalRV/QParamSpec/Norm.lean`'s header, made structural.  The
  only objects the proofs touch are `Circ`, `Cost`, `CostExpr`, `Circ.costN?`, `Circ.costSym`,
  `Circ.pevalAt`, `Circ.wires`, `Layering.opSupports` and `ExH.circDepth`/`opWires`.
  (`measAdderSpec_resourceSlotsFilled` names `BaseCom` only because `measAdderSpec`'s OTHER
  hypotheses do — it supplies none of them.)

  ## ★★★★★★ 2026-08-19 — `cb` LEFT `params`, AND THE RECORD REVERSED.  WHAT MOVED IN THIS FILE.

  Two program-layer changes landed together; `FormalRV/QParamSpec/MeasAdder.lean`'s header states both.
  Read this list as the RESOURCE column's answer to "did any number move?" — and the answer is
  **no number moved, and four statements did**.

  **(1) THE RECORD BASE IS DERIVED.**  `MeasAdder.prog` is `params n` / `program[q: 3·n, c: n]:`
  with body `gidneyAddMeasured(n, 3·n)`, so the shipped term is
  `Circ.call "gidneyAddMeasured" [.var "n", .mul (.lit 3) (.var "n")] MapExpr.idM` (MEASURED by
  `repr`) and `cbOf env = 3 * nOf env`.  Consequences here:
  * `measAdderProg_elab_cost`, `measAdderProg_elab_sups`, `measAdderProg_elab_len` each PIN the
    argument list in a `show`/`rw`, so all three FAILED LOUDLY and are re-transcribed.  They are
    still written literally, not as `_`: that is what made this change visible instead of silent.
  * `measAdder_R_holds` lost its `∀ cb` — upstream's `measAdder_R_count` did, because the binding
    is dead and the quantifier ranged over nothing the program reads.
  * `measAdder_R_space_split_measured` moved off `[("n",2),("cb",0)]`, a point the OLD
    `measAdder_W` EXCLUDED (`3n ≤ cb` reads `6 ≤ 0`), onto `[("n",2)]`, which is PROVED admitted.
  * `measAdder_record_column_follows_cb` became **FALSE** and is split into
    `gadget_record_column_follows_cb` (the original content, on the gadget, where `cb` is still a
    real parameter) and `measAdder_record_column_is_derived_not_declared` (what is true instead).
    ⚠ Its old witness `[38, 37]` cannot be kept verbatim anywhere — see (2).

  **(2) THE RELEASE-TO-SLOT MAP REVERSED.**  `gidneyMeasReverse` allocates in TIME order: the cell
  that runs FIRST gets slot `cb`, the loop's trip `k` gets `cb + 1 + k`, the cell that runs LAST
  gets `cb + n − 1`.  `Circ.measSlots` is therefore ASCENDING `[3n, 4n)` where it was DESCENDING.
  Consequences here:
  * the two `hloop` pins (in `gidneyMeasReverse_elab_cost` and `_elab_len`) transcribe the interior
    cell's second argument and had to follow it from `cb` to `cb + 1 + k`.
  * **AND NOTHING ELSE**, which is a fact about the cost model rather than luck: `Circ.costN?`
    prices by CONSTRUCTOR and `Layering.opSupports` emits one entry per NODE, so neither can see a
    permutation of the record band.  RE-MEASURED on both `R`-side objects at `n ∈ {2,…,8}`:
    `{ t := 7n, toff := n, cliff := 14n−6, rot := 0, meas := n }`, `opWires.length = 14n−6`,
    `circDepth = 12n−5` (19 / 31 / 43 at `n = 2,3,4`).  Not one figure in this file changed.

  ⚠ **AND THE ANTI-VACUITY OBLIGATION IS DISCHARGED HERE TOO** (§R4b).  Every claim in this file is
  `∀ dim env, measAdder_W dim env → …`; had `cbOf` been left reading `"cb"` out of an environment
  that no longer binds it, `W` would have had NO INHABITANT and all of it would have been vacuously
  true with the build green.  `measAdder_R_same_object_at_the_admitted_point` and
  `measAdder_R_count_at_the_admitted_point` spend `measAdder_W_inhabited` so the file cannot be
  read as evidence for a hypothesis nothing satisfies.
-/
-- ⚠ `MeasAdderStructure`, NOT `MeasAdder`: the eleven `*_defines` this file used to carry in a
-- §R0 of its own are ONE copy now, declared there.  The two lanes ran concurrently and each had
-- to compile standalone; on merge the duplicate block was deleted rather than renamed.
import FormalRV.Examples.MeasAdder.Structure
import FormalRV.Examples.DJ.GadgetSpec
import FormalRV.Examples.Grover.GadgetSpec
-- ★ THE ONE STRUCTURAL TRAVERSAL.  `SupLen` below, and `SupW`/`WirL`/`QubL`/`SloL`/`StL`
-- downstream, are INSTANCES of `FormalRV.QParamSpec.Core.Ledger` — the `skip`/`⨾`/`unrollAsc` walk is
-- derived once there, not re-inducted per column.
import FormalRV.QParamSpec.Core.Ledger
-- §R5b: `Circ.measSlots`, the classical-slot column that pairs with `Circ.qubitWires`.
import FormalRV.Shor.Program.Elaborate
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Examples.MeasAdder.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExH (circDepth opWires)
open FormalRV.Shor.Program.Layering (opSupports)
open FormalRV.QParamSpec.Programs (measAdder)

/-! ## §R1. THE FOUR REUSABLE COST RULES

Three of them are IMPORTED, not re-derived (`Grover.cost_seq`, `Grover.cost_unrollAsc_const`,
`Grover.cost_add_eq`, `FormalRV.Examples.DJ.Spec.foldl_const_cliff`).  Only the head/rest loop rule is new: `measAdder`'s
forward propagation is the one loop in the exercise suite whose FIRST cell differs from the rest
(`gidneyFirst` at `i = 0`, `gidneyInterior` after), so `cost_unrollAsc_const` cannot see it. -/

/-- ★ **THE COST OF AN UNROLLED LOOP WHOSE FIRST CELL DIFFERS FROM THE REST.**  `elabAt` produces
    `unrollAsc`, whose cell `0` is the innermost, so the head is the `i = 0` cell.  ∀ trip count. -/
theorem cost_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) (nc : Nat) (c0 c : Cost)
    {g : Nat → Circ}
    (h0 : (g 0).costN? nc env aenv = some c0)
    (hs : ∀ k, (g (k+1)).costN? nc env aenv = some c) :
    ∀ m, (FormalRV.QParam.unrollAsc g (m+1)).costN? nc env aenv
      = some { t := c0.t + m * c.t, toff := c0.toff + m * c.toff, cliff := c0.cliff + m * c.cliff,
               rot := c0.rot + m * c.rot, meas := c0.meas + m * c.meas } :=
  fun m => (FormalRV.QParamSpec.BasisCostAlgebra.costLedger nc env aenv).unrollAsc_head_rest c0 (fun _ => c)
    (fun m => { t := c0.t + m * c.t, toff := c0.toff + m * c.toff,
                cliff := c0.cliff + m * c.cliff, rot := c0.rot + m * c.rot,
                meas := c0.meas + m * c.meas })
    (by
      show ({ t := c0.t + 0 * c.t, toff := c0.toff + 0 * c.toff, cliff := c0.cliff + 0 * c.cliff,
              rot := c0.rot + 0 * c.rot, meas := c0.meas + 0 * c.meas } : Cost) = c0
      cases c0; simp)
    (fun m => by
      show ({ t := c0.t + (m+1) * c.t, toff := c0.toff + (m+1) * c.toff,
              cliff := c0.cliff + (m+1) * c.cliff, rot := c0.rot + (m+1) * c.rot,
              meas := c0.meas + (m+1) * c.meas } : Cost)
        = { t := c0.t + m * c.t, toff := c0.toff + m * c.toff, cliff := c0.cliff + m * c.cliff,
            rot := c0.rot + m * c.rot, meas := c0.meas + m * c.meas } + c
      cases c0; cases c
      simp [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Nat.succ_mul]
      omega)
    m h0 (fun k _ => hs k)

/-- A compile-time branch whose predicate is TRUE costs its `then` arm. -/
private theorem cost_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {x : Cost}
    (ha : (elabAt genv aenv f eenv a).costN? 0 lenv aenv = some x) :
    (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)).costN? 0 lenv aenv = some x :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_pos (Q := fun c => c.costN? 0 lenv aenv = some x)
    genv aenv f eenv a b hp ha

/-- …and a FALSE predicate costs its `else` arm. -/
private theorem cost_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {x : Cost}
    (hb : (elabAt genv aenv f eenv b).costN? 0 lenv aenv = some x) :
    (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)).costN? 0 lenv aenv = some x :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_neg (Q := fun c => c.costN? 0 lenv aenv = some x)
    genv aenv f eenv a b hp hb

/-! ## §R2. THE PER-GADGET COST LEDGER ON THE ELABORATE

One lemma per gadget, at the SAME fuel budgets as `MeasAdderStructure.lean` §S2/§S4 — they are
forced by the definitions, not chosen.

⚠ **TWO ENVIRONMENTS.**  `eenv` is the ELABORATION environment (a `forRange` extends it with its
binder); `lenv` is the environment the cost walk reads.  They are independent here because the
elaborate is GROUND — `FormalRV.Examples.Grover.Spec.costN_env_irrel` is the theorem that says so — but the lemmas are
stated at both so that a loop's cell, elaborated at `("i", …) :: eenv` and costed at `lenv`,
type-checks without a side condition. -/

theorem gidneyFirst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 2 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX, FormalRV.QParam.elab_CX]
  rfl

theorem gidneyInterior_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" args m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 3 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyInterior_defines
  show (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" args m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 4) eenv hfind args hm, hbody,
    show f + 4 = f+1+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX, FormalRV.QParam.elab_CX]
  rfl

/-- ⚠ `gidneyLast`'s incoming-carry `CX` sits behind the `i ≠ 0` TRUNCATION GUARD, so its cost is
    `cliff 1` only where the guard fires.  The hypothesis is the guard, stated rather than assumed:
    at `i = 0` the cost is `cliff 0` and the `n = 1` degeneracy `measAdder_W` excludes is visible
    here on the `R` side too. -/
theorem gidneyLast_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (hi : iE.eval eenv aenv ≠ 0) :
    (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyLast_defines
  show (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" [iE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody,
    show f + 3 = f+1+1+1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := { t := 7, toff := 1 }) rfl
    (cost_elab_ite_pos eenv lenv (f+1) _ _ _ ?_ (x := { cliff := 1 }) rfl)) ?_
  · show (iE.eval eenv aenv != 0) = true
    simp [hi]
  · rfl

theorem finalCxCascade_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (nv : Nat) (hnE : nE.eval eenv aenv = nv) :
    (elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] m)).costN? 0 lenv aenv
      = some { cliff := nv } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := finalCxCascade_defines
  show (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0 { cliff := 1 }
    (fun k => rfl) _) ?_
  simp

/-- **★ THE X-BASIS MEASURED AND-UNCOMPUTE RELEASE COSTS `cliff 7`, `meas 1`** — ∀ `r`, `t`, `c`,
    `s`.

    `H` 1 + `measure` 1 + the `cif` body (`X` 1, `CZ` 3, `X` 1, `X` 1).  ⚠ The `3` is
    `crzCost 0 = { cliff := 3 }` (`GateLang.lean:1449`, `CZ = H·CX·H`) — the cell that the
    computational-basis `Circ.mz` this program used to carry costs `1`, and the `+6` per release is
    the whole of the `8n−6 → 14n−6` correction `MeasAdder.lean` §4 records.

    ⚠ 2026-08-18 — **THE CELL GAINED A RECORD SLOT AND THIS STATEMENT FOLLOWED IT.**  It used to be
    stated on `measure c c ⨾ cif c …` — the release measuring the carry INTO ITSELF — because
    `GateLangLower` discarded `Circ.measure`'s second index.  The lowering now honours it and
    `GidneyPrograms.measANDNRelease r t c s` writes RECORD SLOT `s` (`GidneyPrograms.lean:145`), so
    the circuit here is `measure c s ⨾ cif s …` with `s` ABSTRACT and INDEPENDENT of `c`.
    ⇒ strictly more general than the statement it replaces (the old one is the `s := c` instance).
    ★ **THE NUMBER DID NOT MOVE, AND THAT IS MEASURED, NOT ASSUMED**: `Circ.costN?` charges
    `measure` and `cif` by CONSTRUCTOR, never by index, so `{ cliff := 7, meas := 1 }` is the same
    vector at every `s` — re-measured by `#eval` on the shipped walk before this docstring changed. -/
theorem release_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c s : GExpr) :
    (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))).costN? 0 lenv aenv
      = some { cliff := 7, meas := 1 } := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_measure,
    FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X, FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz]
  rfl

theorem gidneyMeasLastRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (hi : iE.eval eenv aenv ≠ 0) :
    (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] m)).costN? 0 lenv aenv
      = some { cliff := 8, meas := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show (elabAt genv aenv (f + 9 + 1) eenv
    (Circ.call "gidneyMeasLastRev" [iE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_elab_ite_pos eenv lenv (f+7) _ _ _ ?_ (x := { cliff := 1 }) rfl)
    (release_elab_cost eenv lenv f _ _ _ _)) ?_
  · show (iE.eval eenv aenv != 0) = true
    simp [hi]
  · rfl

theorem gidneyMeasInteriorRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt genv aenv (f + 12) eenv
      (Circ.call "gidneyMeasInteriorRev" args m)).costN? 0 lenv aenv
      = some { cliff := 10, meas := 1 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasInteriorRev_defines
  show (elabAt genv aenv (f + 11 + 1) eenv
    (Circ.call "gidneyMeasInteriorRev" args m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 11) eenv hfind args hm, hbody,
    show f + 11 = f+8+1+1+1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := { cliff := 1 }) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := { cliff := 1 }) rfl
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := { cliff := 1 }) rfl
        (release_elab_cost eenv lenv f _ _ _ _)))) ?_
  rfl

theorem gidneyMeasFirstRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args m)).costN? 0 lenv aenv
      = some { cliff := 9, meas := 1 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show (elabAt genv aenv (f + 10 + 1) eenv
    (Circ.call "gidneyMeasFirstRev" args m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := { cliff := 1 }) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := { cliff := 1 }) rfl
      (release_elab_cost eenv lenv f _ _ _ _))) ?_
  rfl

/-- **★★ THE FORWARD PROPAGATION LOOP**, at an ABSTRACT trip count `j + 1`.  This is the one loop
    in the suite whose head cell differs from its tail: `gidneyFirst` (`cliff 2`, no incoming carry)
    at `i = 0`, `gidneyInterior` (`cliff 3`) afterwards.  `1 ≤ m` is not tidiness — at zero trips the
    `ite` on the binder never fires and there is no `gidneyFirst` to charge. -/
theorem gidneyForwardProp_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j+1), toff := j+1, cliff := 3 * j + 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show (elabAt genv aenv (f + 7 + 1) eenv
    (Circ.call "gidneyForwardProp" [mE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt genv aenv (f+6) (("i", (0:Nat) + k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
          (Circ.call "gidneyFirst" [] MapExpr.idM)))
      (mE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [hmE, Nat.sub_zero]
  refine Eq.trans (cost_unrollAsc_head_rest lenv aenv 0
    { t := 7, toff := 1, cliff := 2 } { t := 7, toff := 1, cliff := 3 } ?_ ?_ j) ?_
  · exact cost_elab_ite_neg _ lenv (f+5) _ _ _ rfl
      (gidneyFirst_elab_cost (("i", (0:Nat) + 0) :: eenv) lenv (f+1) _ _ rfl)
  · intro k
    exact cost_elab_ite_pos _ lenv (f+5) _ _ _ rfl
      (gidneyInterior_elab_cost (("i", (0:Nat) + (k+1)) :: eenv) lenv f _ _ rfl)
  · simp only [Option.some_inj, Cost.mk.injEq]
    try (and_intros <;> first | omega | trivial)

theorem gidneyForward_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j+2), toff := j+2, cliff := 3 * j + 3 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gidneyForwardProp_elab_cost eenv lenv f _ _ rfl j ?_)
    (gidneyLast_elab_cost eenv lenv (f+4) _ _ rfl ?_)) ?_
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]
    omega
  · show nE.eval eenv aenv - 1 ≠ 0
    rw [hnE]; omega
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
    try (and_intros <;> first | omega | trivial)

theorem gidneyMeasReverse_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] m)).costN? 0 lenv aenv
      = some { cliff := 10 * j + 17, meas := j + 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show (elabAt genv aenv (f + 15 + 1) eenv
    (Circ.call "gidneyMeasReverse" [nE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  -- ⚠⚠ 2026-08-19 — THE INTERIOR CELL'S SECOND ARGUMENT IS NOW `cb + 1 + k`, NOT `cb`.
  -- `gidneyMeasReverse` allocates its record slots in TIME order: the cell that runs FIRST
  -- (`gidneyMeasLastRev`, on cell `n−1`) is handed slot `cb`, the loop's trip `k` is handed
  -- `cb + 1 + k`, and `gidneyMeasFirstRev` (on cell `0`, running LAST) is handed `cb + n − 1`
  -- (`GidneyPrograms.lean:265-281`).  This `have` PINS the loop body, so the reallocation had to
  -- be transcribed here rather than absorbed — which is why it is written out and not `_`.
  -- ★ THE COST IS UNMOVED, and that is the content: `Circ.costN?` charges `measure`/`cif` by
  -- CONSTRUCTOR and never by index (`release_elab_cost`), so a permutation of the record band
  -- cannot move `{ cliff := 10 * j, meas := j }`.  Re-measured, not assumed.
  have hloop :
      (elabAt genv aenv (f + 13) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1))
                       (.var "k")] MapExpr.idM))).costN? 0 lenv aenv
        = some { cliff := 10 * j, meas := j } := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.QParam.elab_forRange]
    show (FormalRV.QParam.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv) _)
        (nE.eval eenv aenv - 2 - 0)).costN? 0 lenv aenv = _
    rw [hnE]
    show (FormalRV.QParam.unrollAsc _ j).costN? 0 lenv aenv = _
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
      { cliff := 10, meas := 1 } (fun k => ?_) j) ?_
    · exact gidneyMeasInteriorRev_elab_cost _ lenv f _ _ rfl
    · simp only [Option.some_inj, Cost.mk.injEq]
      try (and_intros <;> first | omega | trivial)
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gidneyMeasLastRev_elab_cost eenv lenv (f+4) _ _ _ rfl ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hloop
      (gidneyMeasFirstRev_elab_cost eenv lenv (f+2) _ _ rfl))) ?_
  · show nE.eval eenv aenv - 1 ≠ 0
    rw [hnE]; omega
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
    try (and_intros <;> first | omega | trivial)

/-- **★★★★★ THE MEASURED ADDER'S COST, ON THE ELABORATE, AT ABSTRACT `n ≥ 2`.**
    `{ t := 7n, toff := n, cliff := 14n−6, rot := 0, meas := n }` — the vector `MeasAdder.lean` §4
    states, now a THEOREM at every width rather than a `#guard` at seven of them.

    ⚠⚠ **2026-08-19 — THE SECOND ARGUMENT OF THE ONE `call` MOVED, AND THIS PROOF PINS IT.**
    `cb` left `MeasAdder.prog`'s `params` (a program's slot `c[j]` IS record wire `qubits + j`, so
    the base it hands its callee must be its OWN declared qubit width), and MEASURED (`repr` of the
    shipped `FormalRV.QParamSpec.Programs.measAdder`) the term is now

      `Circ.call "gidneyAddMeasured" [.var "n", .mul (.lit 3) (.var "n")] MapExpr.idM`.

    The `show`/`rw` below carry that list LITERALLY rather than as `_`, so a future change to the
    record base fails HERE, loudly, instead of being absorbed by unification.  ★ The cost vector
    did not move — `Circ.costN?` prices by constructor, never by index — and that is measured on
    both `R`-side objects, not argued (`measAdder_costSym_eq`, `measAdder_peval_costN`). -/
theorem measAdderProg_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2) :
    (elabAt genv aenv (f + 19) eenv measAdder).costN? 0 lenv aenv
      = some { t := 7 * (j+2), toff := j+2, cliff := 14 * (j+2) - 6, rot := 0, meas := j+2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured"
      [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] MapExpr.idM)).costN? 0
      lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gidneyForward_elab_cost eenv lenv (f+7) _ _ rfl j hn)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (finalCxCascade_elab_cost eenv lenv (f+13) _ _ rfl (j+2) ?_)
      (gidneyMeasReverse_elab_cost eenv lenv f _ _ _ rfl j hn))) ?_
  · exact hn
  simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  try (and_intros <;> first | omega | trivial)

/-- The elaborate's cost at the SHIPPED fuel and in `measAdder_W`'s own vocabulary. -/
theorem measAdder_elab_costN (env : VarEnv) (hn : 2 ≤ nOf env) :
    Circ.costN? 0 env [] (elabProg env)
      = some { t := 7 * nOf env, toff := nOf env, cliff := 14 * nOf env - 6, rot := 0,
               meas := nOf env } := by
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  rw [hj]
  exact measAdderProg_elab_cost env env 5 j hj

/-- Peel the FIRST cell off an ascending `Cost` fold.  This is the `CostExpr.eval` mirror of
    `cost_unrollAsc_head_rest`: `CostExpr.sum` folds over `List.range`, so the forward loop's
    head cell has to come off before `FormalRV.Examples.DJ.Spec.foldl_const_cliff` can see a constant body. -/
private theorem foldl_cost_peel (F : Nat → Cost) (m : Nat) (a : Cost) :
    (List.range (m+1)).foldl (fun acc k => acc + F k) a
      = (List.range m).foldl (fun acc k => acc + F (k+1)) (a + F 0) := by
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]

/-! ## §R3. THE SYMBOLIC COST — THE `R`-PATH OBJECT, LOOPS KEPT SYMBOLIC

⚠ **THE COST EXPRESSION IS WRITTEN OUT AND PINNED BY `rfl`.**  It is not a second cost model: it is
the OUTPUT of the shipped walk `Circ.costSym` on the shipped object `Circ.pevalAt genv [] [] 8
measAdder`, and `measAdder_costSym_eq` is the `rfl` that says so.  Delete `Circ.costSym` and the
term below means nothing.  ★ It is also the auditable record of what the `R`-side object IS: three
`iteE`s (two on `n−1 ≠ 0`, one on the loop binder), two `sum`s over `n−1` and `n−2`, one over `n`,
and three `crzAt 0` — one per release. -/

theorem measAdder_costSym_eq :
    Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder) = some
      (.add
        (.add
          (.sum "i" (.lit 0) (.sub (.var "n") (.lit 1))
            (.iteE (.nonzero (.var "i"))
              (.add (.add (.add (.lit { t := 7, toff := 1 }) (.lit { cliff := 1 }))
                          (.lit { cliff := 1 }))
                    (.lit { cliff := 1 }))
              (.add (.add (.lit { t := 7, toff := 1 }) (.lit { cliff := 1 }))
                    (.lit { cliff := 1 }))))
          (.add (.lit { t := 7, toff := 1 })
                (.iteE (.nonzero (.sub (.var "n") (.lit 1)))
                       (.lit { cliff := 1 }) (.lit ({} : Cost)))))
        (.add
          (.sum "i" (.lit 0) (.var "n") (.lit { cliff := 1 }))
          (.add
            (.add
              (.iteE (.nonzero (.sub (.var "n") (.lit 1)))
                     (.lit { cliff := 1 }) (.lit ({} : Cost)))
              (.add (.lit { cliff := 1 })
                    (.add (.lit { meas := 1 })
                          (.add (.add (.lit { cliff := 1 })
                                      (.add (.crzAt (.lit 0)) (.lit { cliff := 1 })))
                                (.lit { cliff := 1 })))))
            (.add
              (.sum "k" (.lit 0) (.sub (.var "n") (.lit 2))
                (.add (.lit { cliff := 1 })
                  (.add (.lit { cliff := 1 })
                    (.add (.lit { cliff := 1 })
                      (.add (.lit { cliff := 1 })
                        (.add (.lit { meas := 1 })
                          (.add (.add (.lit { cliff := 1 })
                                      (.add (.crzAt (.lit 0)) (.lit { cliff := 1 })))
                                (.lit { cliff := 1 }))))))))
              (.add (.lit { cliff := 1 })
                (.add (.lit { cliff := 1 })
                  (.add (.lit { cliff := 1 })
                    (.add (.lit { meas := 1 })
                      (.add (.add (.lit { cliff := 1 })
                                  (.add (.crzAt (.lit 0)) (.lit { cliff := 1 })))
                            (.lit { cliff := 1 })))))))))) := rfl

/-- **★★★★★ THE LOOPS-SYMBOLIC OBJECT COSTS THE SAME VECTOR, AT ABSTRACT `n ≥ 2`.**
    Nothing is elaborated: the two `sum`s are evaluated at an abstract trip count. -/
theorem measAdder_peval_costN (env : VarEnv) (hn : 2 ≤ nOf env) :
    Circ.costN? 0 env [] (Circ.pevalAt genv [] [] rFuel measAdder)
      = some { t := 7 * nOf env, toff := nOf env, cliff := 14 * nOf env - 6, rot := 0,
               meas := nOf env } := by
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  rw [FormalRV.Shor.Program.GateLang.costSymN_sound [] (Circ.pevalAt genv [] [] rFuel measAdder)
    0 _ env measAdder_costSym_eq]
  have eN : GExpr.eval env [] (GExpr.var "n") = nOf env := rfl
  have eN1 : GExpr.eval env [] (GExpr.sub (GExpr.var "n") (GExpr.lit 1)) = nOf env - 1 := rfl
  have eN2 : GExpr.eval env [] (GExpr.sub (GExpr.var "n") (GExpr.lit 2)) = nOf env - 2 := rfl
  have e0 : GExpr.eval env [] (GExpr.lit 0) = 0 := rfl
  have pN1 : GPred.eval env [] (GPred.nonzero (GExpr.sub (GExpr.var "n") (GExpr.lit 1)))
      = true := by
    show (nOf env - 1 != 0) = true
    rw [hj]; rfl
  -- ⚠ THE GUARDS ARE ELIMINATED AS `if`s, NOT AS `Bool`s.  Rewriting only the CONDITION lets `simp`
  -- normalise `true = true` to `True` before the branch is taken, and the fold body then stays a
  -- `Cost` EXPRESSION rather than a constant — at which point `FormalRV.Examples.DJ.Spec.foldl_const_cliff` no longer
  -- matches.  Same ordering trap `DJ.lean:1240` records for `cost_add_eq`.
  have hIfN : ∀ a b : Cost,
      (if GPred.eval env [] (GPred.nonzero (GExpr.sub (GExpr.var "n") (GExpr.lit 1))) = true
       then a else b) = a := by
    intro a b; simp [pN1]
  have hIf0 : ∀ a b : Cost,
      (if GPred.eval (("i", (0:Nat) + 0) :: env) [] (GPred.nonzero (GExpr.var "i")) = true
       then a else b) = b := fun _ _ => rfl
  have hIfs : ∀ (k : Nat) (a b : Cost),
      (if GPred.eval (("i", (0:Nat) + (k+1)) :: env) [] (GPred.nonzero (GExpr.var "i")) = true
       then a else b) = a := fun _ _ _ => rfl
  have hcrz : crzCost 0 = ({ cliff := 3 } : Cost) := rfl
  simp only [CostExpr.eval, eN1, eN2, eN, e0, hIfN, hj, Nat.sub_zero]
  simp only [show j + 2 - 1 = j + 1 from rfl, show j + 2 - 2 = j from rfl]
  simp only [foldl_cost_peel, hIf0, hIfs, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hcrz]
  simp only [FormalRV.Examples.DJ.Spec.foldl_const_cliff, List.length_range]
  simp [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  try omega

/-! ## §R4. `hR` AND `hRsame` -/

/-- **★★★★★ DISCHARGED — `measAdderSpec`'s `hR`.**  The symbolic cost of the loops-symbolic object
    EXISTS and is `{ t := 7n, toff := n, cliff := 14n−6, rot := 0, meas := n }` at every `n ≥ 2`.
    ⚠ Nothing in this proof mentions `BaseCom`, `c_eval`, `pureOf` or a matrix.

    ⚠⚠ **2026-08-19 — THE `∀ cb` IS GONE, AND ITS DEPARTURE IS UPSTREAM'S, NOT MINE.**
    `measAdder_R_count` (`MeasAdder.lean`) now reads `∀ n, 2 ≤ n → ce.eval [("n", n)] [] = …`:
    `cb` left `MeasAdder.prog`'s `params`, so a binding `("cb", cb)` in the environment is DEAD
    (measured: the elaborate is bit-identical with and without it) and the quantifier ranged over
    a variable the program does not read.  This proof follows the definition — `intro n hn`, one
    environment — rather than keeping a `cb` it could no longer use.
    ★ **NOTHING IS LOST, BECAUSE `cb` WAS NEVER WHAT MADE THIS TRUE.**  The cost-independence
    evidence lives where `cb` is still a real caller-supplied parameter: on the GADGET, in
    `MeasAdder.lean` §7's `cb ∈ {0,1,5,37}` sweeps and in `gadget_record_column_follows_cb` (§R5b)
    here.  ⚠ It is NOT re-derivable from this theorem, which is exactly why it had to move rather
    than be dropped. -/
theorem measAdder_R_holds :
    ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder) = some ce ∧ measAdder_R_count ce := by
  refine ⟨_, measAdder_costSym_eq, ?_⟩
  intro n hn
  have hsound := FormalRV.Shor.Program.GateLang.costSymN_sound []
    (Circ.pevalAt genv [] [] rFuel measAdder) 0 _ [("n", n)] measAdder_costSym_eq
  have hdirect := measAdder_peval_costN [("n", n)] (by exact hn)
  exact Option.some.inj (hsound.symm.trans hdirect)

/-- **★★★★★ DISCHARGED — `measAdderSpec`'s `hRsame`.**  The object the COUNT is proved on
    (`Circ.pevalAt`, loops symbolic) and the object the DEPTH and SPACE lines are stated on
    (`elabProg`, loops unrolled) have the same `Circ.costN?` at every `W`-admitted point.

    ⚠ Without this the `R` block is two claims about two circuits nothing relates — the
    content-free shape `MeasAdder.lean:501` names.  Both sides are proved SEPARATELY against the
    same closed form, so this is a weld and not a restatement. -/
theorem measAdder_R_same_object_holds : measAdder_R_same_object := by
  intro _ env hw
  exact (measAdder_elab_costN env hw.1).trans (measAdder_peval_costN env hw.1).symm

/-! ### §R4b. ★★★★★★ THE ANTI-VACUITY OBLIGATION FOR THIS COLUMN, DISCHARGED

⚠⚠ **EVERY THEOREM ABOVE IS `∀ dim env, measAdder_W dim env → …`, SO AN UNINHABITED `W` WOULD MAKE
THIS ENTIRE FILE VACUOUSLY TRUE WITH THE BUILD GREEN.**  That is not hypothetical: `cbOf` used to
read `(GExpr.var "cb").eval env []`, and `GExpr.eval`'s var arm returns `0` for an UNBOUND variable
(`GateLang.lean:79`), so leaving that definition in place after `cb` left `params` would have given
`cbOf env = 0` at every environment and turned `measAdder_W`'s old separation conjunct into
`3n ≤ 0` — contradicting its own `2 ≤ n`.  No `sorry`, no error, no `#guard` failure: just seven
files of theorems about nothing.

`FormalRV.Examples.MeasAdder.Spec.measAdder_W_inhabited` closes that upstream.  The two theorems below spend it, so that
the discharge is visible HERE as well — a `W`-hypothesised theorem is only worth what its
hypothesis is worth, and the reader of the resource column should not have to go and check. -/

/-- ★ `hRsame` AT A POINT, WITH THE `W` WITNESS SUPPLIED — the count object and the depth object
    really do agree somewhere, not merely wherever `W` holds. -/
theorem measAdder_R_same_object_at_the_admitted_point :
    Circ.costN? 0 [("n", 2)] [] (elabProg [("n", 2)])
      = Circ.costN? 0 [("n", 2)] [] (Circ.pevalAt genv [] [] rFuel measAdder) :=
  measAdder_R_same_object_holds 8 [("n", 2)] measAdder_W_inhabited

/-- ★ …and the vector it agrees on is the one `measAdder_R_count` names, at `n = 2`:
    `{ t := 14, toff := 2, cliff := 22, rot := 0, meas := 2 }`.  ⚠ Stated with the numerals rather
    than as `7 * nOf env` so that a change in `nOf`'s reading cannot make this pass by moving both
    sides together. -/
theorem measAdder_R_count_at_the_admitted_point :
    Circ.costN? 0 [("n", 2)] [] (Circ.pevalAt genv [] [] rFuel measAdder)
      = some { t := 14, toff := 2, cliff := 22, rot := 0, meas := 2 } :=
  measAdder_peval_costN [("n", 2)] (Nat.le_refl 2)

#print axioms measAdder_R_same_object_at_the_admitted_point
#print axioms measAdder_R_count_at_the_admitted_point
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_same_object_at_the_admitted_point
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_count_at_the_admitted_point

/-! ## §R5. NEGATIVE CONTROLS, TYPE-LEVEL PINS, AND THE RECORD

⚠ ATTRIBUTABLE: `measAdder_W`'s `2 ≤ n` is load-bearing ON THE RESOURCE SIDE TOO.  At `n = 1` the
single carry is released TWICE — `gidneyMeasLastRev 0` and `gidneyMeasFirstRev` are the same cell —
so `meas = 2` against `toff = 1`, and the invariant "one release per Toffoli" that every `n ≥ 2`
satisfies is broken.

★★ **MOVED 2026-08-16.**  `measAdder_cost_at_width_one` and `measAdder_R_count_is_false_at_width_one`
used to live here.  They are now LIMB 1 of the repaired `measAdder_N_false_at` and are declared in
`FormalRV/QParamSpec/MeasAdder.lean` §5c, because the record's `N_refuted` slot is discharged there and a
theorem downstream of `measAdderSpec` cannot fill a field of it. -/

/-- ★ TYPE-LEVEL PIN: this is EXACTLY `measAdderSpec`'s `hR` hypothesis, not a lookalike. -/
theorem hR_discharged :
    ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder) = some ce ∧ measAdder_R_count ce :=
  measAdder_R_holds

/-- ★ TYPE-LEVEL PIN: this is EXACTLY `measAdderSpec`'s `hRsame` hypothesis. -/
theorem hRsame_discharged : measAdder_R_same_object := measAdder_R_same_object_holds

#print axioms cost_unrollAsc_head_rest
#print axioms measAdderProg_elab_cost
#print axioms measAdder_elab_costN
#print axioms measAdder_costSym_eq
#print axioms measAdder_peval_costN
#print axioms measAdder_R_holds
#print axioms measAdder_R_same_object_holds
#print axioms hR_discharged
#print axioms hRsame_discharged

#verify_clean FormalRV.Examples.MeasAdder.Spec.cost_unrollAsc_head_rest
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyFirst_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyInterior_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyLast_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.finalCxCascade_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.release_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasLastRev_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasInteriorRev_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasFirstRev_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyForwardProp_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyForward_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasReverse_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderProg_elab_cost
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_elab_costN
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_costSym_eq
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_peval_costN
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_holds
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_same_object_holds
#verify_clean FormalRV.Examples.MeasAdder.Spec.hR_discharged
#verify_clean FormalRV.Examples.MeasAdder.Spec.hRsame_discharged

/-- **★★★★★★ THE RECORD ACCEPTS BOTH, IN ITS OWN SLOTS.**  `measAdderSpec`'s NINE hypotheses with
    `hR` (5th) and `hRsame` (8th) SUPPLIED and the other seven still open
    (⚠ TEN until 2026-08-16; `hNrefuted` is now discharged inside `measAdderSpec`) — the record's own
    application, positionally, so no lookalike type can pass. -/
noncomputable def measAdderSpec_resourceSlotsFilled
    (h1 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∃ C : BaseCom dim, lowerProg dim env = some C ∧ 0 < comOps C)
    (h2 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      loopsRun [] env (elabProg env) = true)
    (h3 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (h4 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env)
    (h6 : measAdder_R_depth) (h6b : measAdder_R_space)
    (h7 : measAdder_N_moves) :
    GadgetSpec :=
  measAdderSpec h1 h2 h3 h4 measAdder_R_holds h6 h6b measAdder_R_same_object_holds h7

#print axioms measAdderSpec_resourceSlotsFilled
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderSpec_resourceSlotsFilled

/-! ## §R5b. ★★ THE SPACE LINE, SPLIT INTO ITS TWO COLUMNS

⚠ `Circ.wires` is a MERGED index space: it counts CLASSICAL RECORDS AS WIRES —
`Circ.wires (.measure q c) = [q, c]` and `Circ.wires (.cif c b) = c :: …` (`GateLang.lean:1031`).
Any space claim phrased on it, in a program whose record base is an unconstrained PARAMETER, is
therefore about two index spaces at once.

★★ **THE FIX NEEDS NO LANGUAGE CHANGE — THE FROZEN LAYER ALREADY HAS BOTH COLUMNS.**
`Circ.qubitWires` / `Circ.qubitFootprint` (`GateLang.lean:1115`/`:1142`) answer "how many QUBITS";
`Circ.measSlots` (`Elaborate.lean:62`) answers "which classical slots".  `GateLang.lean:1104-1109`
says so in as many words and names both.  `qubitFootprint` is already LOAD-BEARING elsewhere in the
repo (`Gidney2025Direct.lean:1758`).

⇒ The two independently checkable numbers are `q: 3n` and `c: n`, and the measurement below is
what makes that a fact rather than an aspiration.

★★★★★★ **2026-08-19 — AND THOSE TWO NUMBERS ARE NOW THE PROGRAM'S OWN DECLARATION.**
`MeasAdder.prog` reads `params n` / `program[q: 3·n, c: n]:` with body `gidneyAddMeasured(n, 3·n)`,
because a program's slot `c[j]` IS record wire `qubits + j` — so the base it hands its callee must
be its OWN declared qubit width and can no longer be a free parameter.  MEASURED (`repr` of the
shipped `FormalRV.QParamSpec.Programs.measAdder`): the term is
`Circ.call "gidneyAddMeasured" [.var "n", .mul (.lit 3) (.var "n")] MapExpr.idM`.
⇒ this section's `q: 3n` / `c: n` and the `.prog` header's `q:` / `c:` are the SAME two numbers, and
`cbOf env = 3 * nOf env` (`FormalRV.Examples.MeasAdder.Spec.cbOf_eq`, `rfl`) is the bridge.
⚠ **WHAT THAT COSTS THIS SECTION, STATED PLAINLY: `cb` IS NO LONGER FREE ON THE PROGRAM**, so every
`cb`-sweep here had to move to the GADGET `gidneyAddMeasured n cb` or be restated.  See
`gadget_record_column_follows_cb` and `measAdder_record_column_is_derived_not_declared` below —
one of them is the OLD control, relocated; the other is what replaced its content.

⚠⚠ **2026-08-18 — THIS SECTION USED TO SAY THE SPLIT WAS UNNECESSARY IN PRACTICE, AND THAT WAS THE
DEFECT.**  It read: "the claim `[0,3n)` is right only because `elabCore` aliases the record onto its
own measured qubit", i.e. `Circ.wires`-based `R_space` survived only by the accident that
`measure q q` wrote the record AT the qubit.  `GateLangLower` now HONOURS `Circ.measure`'s record
index and the release cells write a real slot (`GidneyPrograms.lean:145`, `:249-250/258-259/264`),
so the accident is GONE and the aliasing sentence is false.  ⇒ `measAdder_R_space` itself has been
restated onto the pair (`MeasAdder.lean`), two-sided on BOTH columns: qubits exactly `[0, 3n)`,
records exactly `[cb, cb+n)`.  The split is not stylistic; the old line was FALSE.
⚠ **ITS COUNTEREXAMPLE HAS BEEN REPLACED, NOT LOST.**  The refutation used to be "at `cb = 37`,
`n = 2` the slots `37, 38` escape `[0, 3n)`", and there is no `cb = 37` instance of `measAdder` any
more.  It did not have to be weakened: at `cb = 3n` the record band is `[3n, 4n)`, which is
DISJOINT FROM `[0, 3n)` BY CONSTRUCTION, so the merged form is refuted at EVERY admitted width
rather than at one contrived base — MEASURED, `Circ.wires` at `n = 2` is exactly `[0, 8) = [0, 4n)`
and reaches `7 ≥ 6`.  `measAdder_wires_merged_form_is_still_false` is that `rfl`.

⚠⚠ **AND THE SPLIT STILL TURNS THE `n = 1` DEGENERACY INTO A NUMBER — now in the record column
rather than the qubit one.**  At `n = 1` the reverse pass's first and last cells are the same cell,
and BOTH are handed slot `cb`: ONE slot, TWO writes, so `measSlots = [cb, cb]` has length `2`
against `nOf env = 1`.  MEASURED on the gadget at `cb ∈ {0,1,5,37}`: `[0,0]`, `[1,1]`, `[5,5]`,
`[37,37]` — the double write is a property of the cell allocation, not of a particular base.
Records start at `0` and a write is an XOR, so a slot written twice is a defect and not an
inefficiency.  `measAdder_slots_at_width_one` (`MeasAdder.lean` §5c, now `measSlots … = [3, 3]`
because `cbOf envOne = 3`) is that `rfl`, and it is LOAD-BEARING there: it is limb 5 of the
repaired `measAdder_N_false_at`.  The aggregated `Circ.wires` count cannot see it — records and
qubits are summed into one list.
⚠ `measAdder_W` requires `2 ≤ n`, so `n = 1` is OUT of the admitted set, which is exactly why the
degeneracy has to be visible somewhere it is NOT quantified away. -/

/-- **THE SPACE LINE AS TWO COLUMNS**, in the `∃ i` form: every record slot is the slot of SOME
    cell, and there are exactly `n` of them.

    ⚠⚠ **2026-08-18 — THE RECORD CLAUSE WAS FALSE AND IS RESTATED, NOT WEAKENED.**  It used to read
    `∃ i, i < nOf env ∧ s = 3 * i + 2` — "each record sits AT its own carry wire" — which was true
    only while the lowering discarded `Circ.measure`'s record index and the release aliased the
    record onto the carry it was about to reset.  The lowering now honours the index and the cells
    write into the record band, so at `cb = 0`, `n = 2` the slots are `[0, 1]` (MEASURED on the
    gadget) and NEITHER is of the form `3i+2`.  The clause is now `s = cbOf env + i`: "one record
    per cell, somewhere in that cell-indexed band", on the index space the program actually uses.
    ⇒ still two-sided with the length clause, still strictly more than a `Circ.wires` count.

    ⚠⚠ **2026-08-19 — READ THE `∃ i` HONESTLY: IT IS A BAND MEMBERSHIP, NOT AN ADDRESS.**  The
    reverse pass now allocates slots in TIME order, so slot `cbOf env + k` carries the outcome of
    cell `n − 1 − k`, not of cell `k` (MEASURED: `measSlots` is ASCENDING `[3n, 4n)` where it used
    to be DESCENDING — `[9,10,11]` at `n = 3`, formerly `[11,10,9]`).  This clause SURVIVES the
    reversal untouched, and the reason is that its `∃ i, i < nOf env ∧ s = cbOf env + i` never said
    WHICH cell wrote `s`: it is a `∀ s ∈ …, ∃ i` over the band with no positional content, exactly
    like `measAdder_R_space`'s membership pair.  ⇒ nothing in the space column pins the
    release-to-slot map.  That is a limitation of this Prop, recorded here rather than left to be
    discovered; `MeasAdder.lean` §7 carries the three `#guard`s that pin the allocation.

    ⚠ NOT DISCHARGED HERE.  The discharge is `measAdder_R_space_split_holds`
    (`FormalRV/QParamSpec/MeasAdderSpace.lean` §Q8); its `sAll_carries` rung still names the old `3i+2`
    slot and has to follow this restatement.  `measAdder_R_space_split_measured` below is
    instantiation, not the claim, and the loop rungs are §R6's. -/
def measAdder_R_space_split : Prop :=
  ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      -- the QUBIT column: exactly `[0, 3n)`, two-sided, so `3n` is tight and not a ceiling
      (∀ w ∈ Circ.qubitWires env [] (elabProg env), w < 3 * nOf env)
    ∧ (∀ w, w < 3 * nOf env → w ∈ Circ.qubitWires env [] (elabProg env))
      -- the RECORD column: `n` records, one per carry, each at its own cell's slot `cb + i`
    ∧ (Circ.measSlots (elabProg env) env []).length = nOf env
    ∧ (∀ s ∈ Circ.measSlots (elabProg env) env [], ∃ i, i < nOf env ∧ s = cbOf env + i)

/-- ⚠ INSTANTIATION, AND LABELLED AS SUCH — `#guard` is never the claim in this suite.

    ⚠⚠ **AND IT IS CAPPED AT `n = 2`, WHICH IS THE DEGENERATE WIDTH.**  The kernel does not reduce
    `elabProg` at `n ≥ 3` under `elabFuel = 24` — the interior loop becomes non-empty exactly
    there (`MeasAdder.lean:214`'s fuel plateau is the same boundary), and `rfl` blows up.  So this
    theorem is ONE point, at the width where the interior loop is EMPTY, and it should not be read
    as covering the shape.  The same cap is already recorded in this suite for `circDepth`
    (`.refactor/HANDOFF_2026-08-15b.md` §5): `n ≤ 4` in seconds, `n = 5` not in ten minutes.

    MEASURED BY `#eval` DURING DEVELOPMENT, recorded here because the kernel cannot carry it —
    treat as evidence about the shape, NOT as a proof.  ⚠⚠ **RE-MEASURED 2026-08-19, ON THE
    PROGRAM'S OWN ENVIRONMENT `[("n", n)]`** (the previous table was taken at a dead `("cb", 0)`
    binding and its slot lists are STALE in two ways at once — wrong base AND wrong order):
    `qubitWires`, deduplicated and sorted, is exactly `[0, 3n)` at `n ∈ {2,3,4,5}` and is
    `[0,1,2,3,4]` at `n = 1` (which escapes `[0, 3)` — the `n = 1` qubit degeneracy), and
    `measSlots` is `[3,3]`, `[6,7]`, `[9,10,11]`, `[12,13,14,15]`, `[15,16,17,18,19]` at `n = 1..5`
    — i.e. exactly `[3n, 4n)` ASCENDING, length `n` for `n ≥ 2`, and length `2` at `n = 1`.
    ⚠ The slot list has MOVED TWICE.  It was `[2]`,`[5,2]`,`[8,5,2]`,… — the CARRY WIRES `3i+2` —
    while the lowering discarded the record index; then `[0,0]`,`[1,0]`,`[2,1,0]`,… (base `cb`,
    DESCENDING) while each cell wrote the slot named by its own index; it is now `[3n, 4n)`
    ASCENDING, because the base is derived (`cbOf = 3n`) and the reverse pass allocates in TIME
    order.  Neither move touched the two NUMBERS this theorem checks.

    ★★★★★★ **2026-08-19 — THE ENVIRONMENT IS NOW ONE `measAdder_W` ADMITS, AND THAT IS A REPAIR,
    NOT A RENAME.**  It was `[("n", 2), ("cb", 0)]`, and the old `measAdder_W` carried
    `3 * nOf env ≤ cbOf env`, i.e. `6 ≤ 0` — **FALSE**.  So this theorem was an instantiation at a
    point the spec EXCLUDED: evidence about a configuration no obligation here quantifies over,
    which is the objection `MeasAdder.lean` already makes about `#guard`s at excluded points, left
    unapplied to a theorem.  At `[("n", 2)]` the point is admitted and PROVED admitted —
    `FormalRV.Examples.MeasAdder.Spec.measAdder_W_inhabited : measAdder_W 8 [("n", 2)]` — so the instantiation is now
    evidence about the shape `measAdder_R_space_split` actually claims.
    `measAdder_R_space_split_at_the_admitted_point` below carries that link as a TYPE. -/
theorem measAdder_R_space_split_measured :
    -- SIX distinct qubits, and all of them below `3n = 6` ⇒ the qubit column is exactly `[0,6)`.
    -- (Stated via `eraseDups` rather than `qubitFootprint`: the latter's `mergeSort` does not
    --  reduce under `rfl`, and `decide` is not permitted in a theorem in this suite.)
    (Circ.qubitWires [("n", 2)] [] (elabProg [("n", 2)])).eraseDups.length = 6
      ∧ (Circ.qubitWires [("n", 2)] [] (elabProg [("n", 2)])).all
          (fun w => Nat.blt w 6) = true
    -- …and TWO records, one per carry — the second, independent number.
      ∧ (Circ.measSlots (elabProg [("n", 2)]) [("n", 2)] []).length = 2
    -- …at `[3n, 4n) = [6, 8)`, ASCENDING.  ★ THE POSITIONS, not just the count: a length clause
    -- cannot see the base and a set-valued clause cannot see the order, and both moved in 2026-08.
      ∧ Circ.measSlots (elabProg [("n", 2)]) [("n", 2)] [] = [6, 7] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ★ **AND THE POINT IT IS MEASURED AT IS ONE THE SPEC ADMITS — AS A TYPE, NOT AS A COMMENT.**
    `measAdder_W_inhabited` is `measAdder_W 8 [("n", 2)]`; this theorem is nothing but the pair
    "the environment above" / "that witness", so the two cannot drift apart silently.  ⚠ Without it
    the repair of `measAdder_R_space_split_measured`'s environment is a claim in a docstring. -/
theorem measAdder_R_space_split_at_the_admitted_point : measAdder_W 8 [("n", 2)] :=
  measAdder_W_inhabited

/-- ⚠⚠⚠ **RESTATED 2026-08-19 — THE THEOREM THAT SAT HERE IS NOW FALSE, ON TWO INDEPENDENT COUNTS,
    AND BOTH ARE RECORDED RATHER THAN REPOINTED.**

    It read `Circ.measSlots (elabProg [("n",2),("cb",37)]) … = [38, 37]`, and its job was to be the
    ATTRIBUTABLE control for the record index being honoured: at `cb = 37` the record column FOLLOWS
    `cb`, where under the lowering that discarded `Circ.measure`'s record index the same `#eval`
    returned `[5, 2]`, the CARRY WIRES, at every `cb`.  What broke it:

    1. **THE OBJECT.**  `cb` left `MeasAdder.prog`'s `params`, so `("cb", 37)` is a DEAD binding and
       `elabProg` no longer reads it.  MEASURED: `measSlots` at `[("n",2),("cb",37)]` is `[6, 7]` —
       the same list as at `[("n", 2)]`.  There is no `cb = 37` instance of `measAdder` to be about.
    2. **THE ORDER.**  Even on an object with a free base the witness would not be `[38, 37]` any
       more: `gidneyMeasReverse` allocates in TIME order since 2026-08-19, so the column is
       ASCENDING.  MEASURED on the gadget: `gidneyAddMeasured 2 37` gives `[37, 38]`.

    ⚠ Note (2) means the original witness cannot be kept verbatim anywhere, and I am not pretending
    otherwise — the handoff report for this change predicted `[7, 6]` for the program, which was
    measured BEFORE the time-order fix and is stale in the same direction.

    ⇒ THE CONTROL IS SPLIT IN TWO, and neither half is the other's restatement:
    * `gadget_record_column_follows_cb` keeps the ORIGINAL CONTENT — "the release address is not a
      hard-coded constant" — on the GADGET, the only object with a free record base left, at TWO
      different literal bases so the dependence is exhibited rather than asserted;
    * `measAdder_record_column_is_derived_not_declared` states what is TRUE of the program and is
      the exact negation of the old theorem's premise: its column does NOT follow the environment.
      ⚠ That is NEW content, not a weakening — it is the fact that the base is derived. -/
theorem gadget_record_column_follows_cb :
    Circ.measSlots
        (FormalRV.QParam.elabAt genv [] elabFuel []
          (Circ.call "gidneyAddMeasured" [GExpr.lit 2, GExpr.lit 37] MapExpr.idM)) [] []
      = [37, 38]
  ∧ Circ.measSlots
        (FormalRV.QParam.elabAt genv [] elabFuel []
          (Circ.call "gidneyAddMeasured" [GExpr.lit 2, GExpr.lit 0] MapExpr.idM)) [] []
      = [0, 1] :=
  ⟨rfl, rfl⟩

/-- ⚠⚠ **THE PROGRAM'S RECORD COLUMN IGNORES THE ENVIRONMENT — SAME LIST AT `cb = 37` AS AT NO
    `cb` AT ALL.**  This is the half of the old control that is genuinely new: the base is DERIVED
    from the program's own declared qubit width (`cbOf env = 3 * nOf env`, `FormalRV.Examples.MeasAdder.Spec.cbOf_eq`), so
    a caller cannot move it and a stale `("cb", _)` binding cannot make the spec look like it is
    about a different configuration than it is.

    ★ ATTRIBUTABLE: `37` is the base the OLD control used, so if the program ever re-acquires a free
    record base this `rfl` fails rather than passing for a new reason.  The pairing with
    `gadget_record_column_follows_cb` is what makes it a control and not a tautology: the SAME
    gadget, called at `37`, DOES move to `[37, 38]`, so `[6, 7]` here is attributable to the
    program's argument being `3·n` and to nothing else. -/
theorem measAdder_record_column_is_derived_not_declared :
    Circ.measSlots (elabProg [("n", 2), ("cb", 37)]) [("n", 2), ("cb", 37)] [] = [6, 7]
  ∧ Circ.measSlots (elabProg [("n", 2)]) [("n", 2)] [] = [6, 7] :=
  ⟨rfl, rfl⟩

/-- ⚠⚠ **THE OLD `Circ.wires` FORM OF `measAdder_R_space` IS STILL REFUTED — AND NO LONGER NEEDS A
    CONTRIVED BASE.**  Its first conjunct was `∀ w ∈ Circ.wires env [] (elabProg env), w < 3 * nOf
    env`, and `Circ.wires` MERGES qubit indices with record slots.  The refutation used to be
    "at `cb = 37` the slots `37, 38` escape `[0, 6)`", which is unstateable now (see
    `gadget_record_column_follows_cb`).

    It did not have to be weakened.  `cbOf env = 3 * nOf env` puts the record band at `[3n, 4n)`,
    DISJOINT FROM the qubit band `[0, 3n)` BY CONSTRUCTION — so the merged list runs to `4n` at
    EVERY admitted width and the old form is false everywhere rather than at one point.  MEASURED:
    `Circ.wires` at `[("n", 2)]`, deduplicated and sorted, is exactly `[0, 8)`, and `7 ≥ 6`.
    ⇒ strictly stronger evidence than the `cb = 37` witness it replaces, and it is evidence the old
    aliasing base could not have produced. -/
theorem measAdder_wires_merged_form_is_still_false :
    (Circ.wires [("n", 2)] [] (elabProg [("n", 2)])).all (fun w => Nat.blt w 6) = false
  ∧ (Circ.wires [("n", 2)] [] (elabProg [("n", 2)])).all (fun w => Nat.blt w 8) = true :=
  ⟨rfl, rfl⟩

#print axioms measAdder_R_space_split_measured
#print axioms measAdder_R_space_split_at_the_admitted_point
#print axioms gadget_record_column_follows_cb
#print axioms measAdder_record_column_is_derived_not_declared
#print axioms measAdder_wires_merged_form_is_still_false
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_space_split_measured
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_space_split_at_the_admitted_point
#verify_clean FormalRV.Examples.MeasAdder.Spec.gadget_record_column_follows_cb
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_record_column_is_derived_not_declared
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_wires_merged_form_is_still_false

/-! ## §R6. TOWARD `hRspace` — THE TWO LOOP-MEMBERSHIP RUNGS

⚠ `measAdder_R_space` is NOT discharged here; see the report.  What IS landed is the pair of rungs
it needs on BOTH sides: membership travels into and out of an `unrollAsc` through `Circ.wires`, at
an ABSTRACT cell family and trip count.  The lower bound ("every wire < 3n IS touched") needs the
first; the upper bound ("every wire touched is < 3n") needs the second. -/

/-- Membership travels into an `unrollAsc` from any cell. -/
theorem mem_wires_unrollAsc (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) (w : Nat) :
    ∀ (m k : Nat), k < m → w ∈ (g k).wires env aenv →
      w ∈ (FormalRV.QParam.unrollAsc g m).wires env aenv := by
  intro m
  induction m with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
      intro k hk hw
      rw [FormalRV.QParam.unrollAsc_succ]
      show w ∈ (FormalRV.QParam.unrollAsc g m).wires env aenv ++ (g m).wires env aenv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact List.mem_append_left _ (ih k h hw)
      · exact List.mem_append_right _ hw

/-- …and out of it. -/
theorem mem_wires_unrollAsc_inv (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) (w : Nat) :
    ∀ (m : Nat), w ∈ (FormalRV.QParam.unrollAsc g m).wires env aenv →
      ∃ k, k < m ∧ w ∈ (g k).wires env aenv := by
  intro m
  induction m with
  | zero => intro hw; exact absurd hw (by simp [FormalRV.QParam.unrollAsc, Circ.wires])
  | succ m ih =>
      intro hw
      rw [FormalRV.QParam.unrollAsc_succ] at hw
      replace hw : w ∈ (FormalRV.QParam.unrollAsc g m).wires env aenv ++ (g m).wires env aenv := hw
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨k, hk, hkw⟩ := ih h
        exact ⟨k, Nat.lt_succ_of_lt hk, hkw⟩
      · exact ⟨m, Nat.lt_succ_self m, h⟩

/-! ## §R7. `hRdepth` CONJUNCT 1 — THE NON-VACUITY GUARD, DISCHARGED

⚠ **THIS CONJUNCT IS THE ONE THAT CARRIES THE LOAD.**  `ExH.circDepth` is built on
`Layering.supportsOf = (opSupports …).getD []`, so on a circuit the walk REFUSES it returns depth
`0` and `opWires` returns `[]` — and the other two conjuncts of `measAdder_R_depth` would then be
two claims about a circuit nobody analysed.  `Grover.lean:3528`
(`grover_R_depth_clause_is_not_decoration`) compiles that observation; this is the same conjunct,
discharged for `measAdder` at ABSTRACT `dim`, `env`, offset and dependency set. -/

private theorem opSupports_seq_isSome (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ctrls deps : List Nat) (a b : Circ)
    (ha : (opSupports env aenv off ctrls deps a).isSome = true)
    (hb : (opSupports env aenv off ctrls deps b).isSome = true) :
    (opSupports env aenv off ctrls deps (a ⨾ b)).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
  show (match opSupports env aenv off ctrls deps a, opSupports env aenv off ctrls deps b with
        | some x, some y => some (x ++ y) | _, _ => none).isSome = true
  rw [hx, hy]; rfl

private theorem opSupports_ite_isSome {env : VarEnv} {aenv : ArrEnv} {off : Nat}
    {ctrls deps : List Nat} {p : Prop} [Decidable p] {a b : Circ}
    (ha : (opSupports env aenv off ctrls deps a).isSome = true)
    (hb : (opSupports env aenv off ctrls deps b).isSome = true) :
    (opSupports env aenv off ctrls deps (if p then a else b)).isSome = true := by
  by_cases h : p
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

private theorem opSupports_unrollAsc_isSome (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ctrls deps : List Nat) (g : Nat → Circ)
    (hg : ∀ k, (opSupports env aenv off ctrls deps (g k)).isSome = true) :
    ∀ m, (opSupports env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m)).isSome = true := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [FormalRV.QParam.unrollAsc_succ]
      exact opSupports_seq_isSome env aenv off ctrls deps _ _ ih (hg k)

theorem gidneyFirst_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args m))).isSome = true
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX, FormalRV.QParam.elab_CX]
  rfl

theorem gidneyInterior_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyInterior_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" args m))).isSome = true
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 4) eenv hfind args hm, hbody,
    show f + 4 = f+1+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX, FormalRV.QParam.elab_CX]
  rfl

theorem gidneyLast_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyLast_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" args m))).isSome = true
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX, FormalRV.QParam.elab_ite,
    FormalRV.QParam.elab_CX, FormalRV.QParam.elab_skip]
  exact opSupports_seq_isSome lenv aenv off [] deps _ _ rfl (opSupports_ite_isSome rfl rfl)

theorem finalCxCascade_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] m))).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := finalCxCascade_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] m))).isSome = true
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  refine opSupports_unrollAsc_isSome lenv aenv off [] deps _ (fun k => ?_) _
  simp only [FormalRV.QParam.elab_CX]
  rfl

/-- **★ THE RELEASE PASSES THE SUPPORTS WALK.**  ⚠ The `CZ` fixup is a `ctrl` over an `Rz`, and
    `Layering.opSupports` accepts `Rz` at up to ONE accumulated control (`Layering.lean:101`) — the
    same node `Norm.lean`'s `ctrlFree` refuses.  The `H` and the `measure` sit at ZERO controls,
    which is what their arms require; nothing in `measAdder` puts either under a quantum control.

    ⚠ 2026-08-18 — stated on `measure c s ⨾ cif s …` now (the record slot the lowering honours),
    with `s` ABSTRACT: `Layering.opSupports` dispatches on the CONSTRUCTOR and threads the `cif`
    index into `deps`, so acceptance is independent of whether `s` is `c`.  Strictly more general
    than the `s := c` statement it replaces. -/
theorem release_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c s : GExpr)
    (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c))))).isSome = true := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_measure,
    FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X, FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz]
  rfl

theorem gidneyMeasLastRev_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasLastRev_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" args m))).isSome = true
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind args hm, hbody,
    show f + 9 = f+8+1 from rfl]
  refine opSupports_seq_isSome lenv aenv off [] deps _ _ ?_
    (release_elab_sups eenv lenv f _ _ _ _ _ _)
  simp only [Circ.substE]
  exact opSupports_ite_isSome rfl rfl

theorem gidneyMeasInteriorRev_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 12) eenv
        (Circ.call "gidneyMeasInteriorRev" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasInteriorRev_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" args m))).isSome = true
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 11) eenv hfind args hm, hbody,
    show f + 11 = f+8+1+1+1 from rfl]
  exact opSupports_seq_isSome lenv aenv off [] deps _ _ rfl
    (opSupports_seq_isSome lenv aenv off [] deps _ _ rfl
      (opSupports_seq_isSome lenv aenv off [] deps _ _ rfl
        (release_elab_sups eenv lenv f _ _ _ _ _ _)))

theorem gidneyMeasFirstRev_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args m))).isSome = true
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  exact opSupports_seq_isSome lenv aenv off [] deps _ _ rfl
    (opSupports_seq_isSome lenv aenv off [] deps _ _ rfl
      (release_elab_sups eenv lenv f _ _ _ _ _ _))

theorem gidneyForwardProp_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] m))).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] m))).isSome = true
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  refine opSupports_unrollAsc_isSome lenv aenv off [] deps _ (fun k => ?_) _
  rw [show f + 6 = f+5+1 from rfl]
  simp only [FormalRV.QParam.elab_ite]
  exact opSupports_ite_isSome
    (gidneyInterior_elab_sups _ lenv f _ _ rfl off deps)
    (gidneyFirst_elab_sups _ lenv (f+1) _ _ rfl off deps)

theorem gidneyForward_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] m))).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] m))).isSome = true
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  exact opSupports_seq_isSome lenv aenv off [] deps _ _
    (gidneyForwardProp_elab_sups eenv lenv f _ _ rfl off deps)
    (gidneyLast_elab_sups eenv lenv (f+4) _ _ rfl off deps)

theorem gidneyMeasReverse_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 16) eenv
        (Circ.call "gidneyMeasReverse" [nE, cbE] m))).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] m))).isSome = true
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_forRange]
  refine opSupports_seq_isSome lenv aenv off [] deps _ _
    (gidneyMeasLastRev_elab_sups eenv lenv (f+4) _ _ rfl off deps)
    (opSupports_seq_isSome lenv aenv off [] deps _ _ ?_
      (gidneyMeasFirstRev_elab_sups eenv lenv (f+2) _ _ rfl off deps))
  refine opSupports_unrollAsc_isSome lenv aenv off [] deps _ (fun k => ?_) _
  exact gidneyMeasInteriorRev_elab_sups _ lenv f _ _ rfl off deps

theorem measAdderProg_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (off : Nat)
    (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 19) eenv measAdder)).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 18 + 1) eenv
      (Circ.call "gidneyAddMeasured"
        [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] MapExpr.idM))).isSome = true
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact opSupports_seq_isSome lenv aenv off [] deps _ _
    (gidneyForward_elab_sups eenv lenv (f+7) _ _ rfl off deps)
    (opSupports_seq_isSome lenv aenv off [] deps _ _
      (finalCxCascade_elab_sups eenv lenv (f+13) _ _ rfl off deps)
      (gidneyMeasReverse_elab_sups eenv lenv f _ _ _ rfl off deps))

/-- **★★★★★ CONJUNCT 1 OF `measAdder_R_depth`, DISCHARGED** — the supports walk ACCEPTS the
    elaborated measured adder, at every `W`-admitted point.  ⚠ `_hw` is unused: the walk's domain is
    a property of the CONSTRUCTORS, not of `n`.  That is a claim, not an oversight. -/
theorem measAdder_R_depth_supports (dim : Nat) (env : VarEnv) (_hw : measAdder_W dim env) :
    (opSupports env [] 0 [] [] (elabProg env)).isSome = true :=
  measAdderProg_elab_sups env env 5 0 []

/-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL: the guard is NOT free.  The UN-elaborated program is a
    `Circ.call`, and `Layering.opSupports` has no `call` arm — it REFUSES, at every environment.
    So conjunct 1 is exactly the statement that elaboration happened. -/
theorem measAdder_R_depth_supports_is_not_free (env : VarEnv) :
    (opSupports env [] 0 [] [] measAdder).isSome = false := rfl

/-- **★ WHAT REMAINS OF `hRdepth`, EXACTLY.**  With conjunct 1 discharged, `measAdder_R_depth`
    reduces to the two NUMERIC equations and nothing else.  Same shape as `DJ.lean:2801`'s
    `dj_R_depth_of_depth_eq`.  ⚠ Neither equation is proved here — see the report. -/
-- ⚠ `hd`'s `cbOf env % 2 = 0` GUARD IS GONE, 2026-08-18, AND IT IS GONE BECAUSE `measAdder_W` GREW
-- `3n ≤ cb`.  The guard existed because the ASAP depth genuinely depends on the record base
-- (`Layering.opSupports` merges qubits and record slots into ONE index space, so an ALIASING `cb`
-- serialises a cell: measured, `n = 2`, `cb = 1`, depth `20` against `12n − 5 = 19`).  Every such
-- alias needs `cb < 2n`, and `W`'s separation clause excludes them all — so the parity guard was a
-- SECOND mechanism for a fact `W` now states, and `SPEC_NORM.md`'s one-canonical-path rule says to
-- delete it.  ⇒ `hd` is now unguarded, which makes this reduction STRICTLY less demanding to state
-- and STRICTLY more informative to have.
theorem measAdder_R_depth_of_depth_and_ops
    (hd : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      circDepth env [] (elabProg env) = 12 * nOf env - 5)
    (ho : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      (opWires env [] (elabProg env)).length = 14 * nOf env - 6) :
    measAdder_R_depth :=
  fun dim env hw =>
    ⟨measAdder_R_depth_supports dim env hw, hd dim env hw, ho dim env hw⟩

#print axioms measAdderProg_elab_sups
#print axioms measAdder_R_depth_supports
#print axioms measAdder_R_depth_supports_is_not_free
#print axioms measAdder_R_depth_of_depth_and_ops

#verify_clean FormalRV.Examples.MeasAdder.Spec.release_elab_sups
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyForwardProp_elab_sups
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasReverse_elab_sups
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderProg_elab_sups
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_supports
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_supports_is_not_free
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_of_depth_and_ops

/-! ## §R8. ★★★ THE TWO COLUMNS, COMPOSED — `measAdder` IS 5 OF 10 (4 here + the `N` line)

`measAdderSpec_structuralSlotsFilled` (`MeasAdderStructure.lean`) fills `hLowers`/`hLoopsLive` and
leaves the resource pair open; `measAdderSpec_resourceSlotsFilled` (§R4) fills `hR`/`hRsame` and
leaves the structural pair open.  Neither shows the two columns COMPOSE — each is consistent with
the other lane's slots being unfillable.  This does, and it is the only place the number "4 of 10"
is a type rather than a tally: the FIVE hypotheses below are EXACTLY what `measAdder` still
owes.  (⚠ It was SIX until 2026-08-16, when `hNrefuted` was discharged inside `measAdderSpec` —
see `MeasAdder.lean` §5c.)

⚠ Read the five honestly.  `hS` and `hA` are the semantic column and nothing in either file touches
`c_eval`.  `hRdepth` is REDUCED, not open — `measAdder_R_depth_supports` (§R7) already discharges
its non-vacuity conjunct, so `measAdder_R_depth_of_depth_and_ops` takes it to the two numeric
conjuncts `12n−5` and `14n−6`.  `hRspace` has two of its rungs landed (§R6).  `hNmoves` is an
instance of `hS`.  So the five are really "two hard (S, A), two reduced, one derived". -/
noncomputable def measAdderSpec_fourSlotsFilled
    (hS : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env)
    (hRdepth : measAdder_R_depth) (hRspace : measAdder_R_space)
    (hNmoves : measAdder_N_moves) :
    GadgetSpec :=
  measAdderSpec measAdder_lowers_holds measAdder_loopsLive_holds hS hA
    measAdder_R_holds hRdepth hRspace measAdder_R_same_object_holds hNmoves

#print axioms measAdderSpec_fourSlotsFilled
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderSpec_fourSlotsFilled

/-! ## §R9. `hRdepth` CONJUNCT 3 — THE OPERATION COUNT `14n − 6`, DISCHARGED ∀-PARAMETRICALLY

⚠ **THIS IS A COUNT, NOT A SCHEDULE.**  `measAdder_R_depth`'s third conjunct
`(opWires env [] (elabProg env)).length = 14n − 6` asks how many operations the shipped supports
walk emits; the second conjunct (`circDepth = 12n − 5`) asks when each of them runs.  Only the
first is a fold over the syntax, and that is why it closes here on the SAME skeleton as §R2/§R7
while the depth line does not — see the note at the end of this section.

⚠ **`14n − 6` IS THE SAME NUMBER AS THE `cliff` FIELD OF `measAdder_R_count` AND IT IS NOT THE SAME
CLAIM.**  `Circ.costN?` charges `crzCost 0 = { cliff := 3 }` for the release's `CZ`;
`Layering.opSupports` emits ONE entry for it.  The release is `cliff 7` there (`release_elab_cost`)
and `6` operations here (`release_elab_len`).  The two columns agree on the total by arithmetic
accident of this program, not by construction, and neither is derivable from the other. -/

/-- **The supports walk ACCEPTS `c` and emits exactly `k` operations.**  Stated as `some L` with a
    length rather than as `(supportsOf …).length`: `supportsOf` is `(opSupports …).getD []`, so a
    REFUSED walk would read as length `0` and every count claim would be refusal-satisfiable —
    the `supportsof-getd` defect class.  `isSome` is built into the shape here. -/
def SupLen (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (c : Circ) (k : Nat) : Prop :=
  ∃ L : List (Bool × List Nat),
    opSupports env aenv off ctrls deps c = some L ∧ L.length = k

theorem SupLen_seq {env : VarEnv} {aenv : ArrEnv} {off : Nat} {ctrls deps : List Nat}
    {a b : Circ} {ka kb : Nat}
    (ha : SupLen env aenv off ctrls deps a ka)
    (hb : SupLen env aenv off ctrls deps b kb) :
    SupLen env aenv off ctrls deps (a ⨾ b) (ka + kb) := by
  obtain ⟨x, hx, hxl⟩ := ha
  obtain ⟨y, hy, hyl⟩ := hb
  refine ⟨x ++ y, ?_, ?_⟩
  · show (match opSupports env aenv off ctrls deps a, opSupports env aenv off ctrls deps b with
          | some u, some v => some (u ++ v) | _, _ => none) = _
    rw [hx, hy]
  · rw [List.length_append, hxl, hyl]

theorem SupLen_skip {env : VarEnv} {aenv : ArrEnv} {off : Nat} {ctrls deps : List Nat} :
    SupLen env aenv off ctrls deps Circ.skip 0 := ⟨[], rfl, rfl⟩

/-- ★ **`SupLen` IS AN INSTANCE OF THE ONE TRAVERSAL** (`FormalRV/QParamSpec/Core/Ledger.lean`) — the `Nat`
    addition ledger, the same carrier `GroverInit`'s amplitude-iterate column uses. -/
def supLenLedger (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat) :
    FormalRV.QParamSpec.Core.Ledger Nat :=
  FormalRV.QParamSpec.Core.Ledger.ofNat (SupLen env aenv off ctrls deps) SupLen_skip
    (fun ha hb => SupLen_seq ha hb)

/-- A compile-time branch whose predicate is TRUE contributes its `then` arm's operations. -/
private theorem sup_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {off : Nat} {deps : List Nat} {k : Nat}
    (ha : SupLen lenv aenv off [] deps (elabAt genv aenv f eenv a) k) :
    SupLen lenv aenv off [] deps (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) k :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_pos (Q := fun c => SupLen lenv aenv off [] deps c k)
    genv aenv f eenv a b hp ha

/-- …and a FALSE predicate its `else` arm's. -/
private theorem sup_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {off : Nat} {deps : List Nat} {k : Nat}
    (hb : SupLen lenv aenv off [] deps (elabAt genv aenv f eenv b) k) :
    SupLen lenv aenv off [] deps (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) k :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_neg (Q := fun c => SupLen lenv aenv off [] deps c k)
    genv aenv f eenv a b hp hb

/-- The operation count of an unrolled loop with a CONSTANT cell, at abstract trip count. -/
theorem SupLen_unrollAsc_const (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    {g : Nat → Circ} (c : Nat) (hg : ∀ k, SupLen env aenv off ctrls deps (g k) c) :
    ∀ m, SupLen env aenv off ctrls deps (FormalRV.QParam.unrollAsc g m) (m * c) :=
  fun m => (supLenLedger env aenv off ctrls deps).unrollAsc (fun _ => c) (fun m => m * c)
    (Nat.zero_mul c) (fun m => Nat.succ_mul m c) m (fun k _ => hg k)

/-- ★ **THE OPERATION COUNT OF AN UNROLLED LOOP WHOSE FIRST CELL DIFFERS FROM THE REST** — the
    `opSupports` mirror of `cost_unrollAsc_head_rest` (§R1).  `measAdder`'s forward propagation is
    the one loop in the exercise suite that needs it: `gidneyFirst` at `i = 0` emits three
    operations, `gidneyInterior` four. -/
theorem SupLen_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ctrls deps : List Nat) {g : Nat → Circ} (c0 c : Nat)
    (h0 : SupLen env aenv off ctrls deps (g 0) c0)
    (hs : ∀ k, SupLen env aenv off ctrls deps (g (k+1)) c) :
    ∀ m, SupLen env aenv off ctrls deps (FormalRV.QParam.unrollAsc g (m+1)) (c0 + m * c) :=
  fun m => (supLenLedger env aenv off ctrls deps).unrollAsc_head_rest c0 (fun _ => c)
    (fun m => c0 + m * c)
    (by show c0 + 0 * c = c0; omega)
    (fun m => by show c0 + (m + 1) * c = c0 + m * c + c; rw [Nat.succ_mul, Nat.add_assoc])
    m h0 (fun k _ => hs k)

/-! ### The per-gadget operation ledger — one lemma per gadget, at the SAME fuel budgets as §R2/§R7,
and at ABSTRACT offset and dependency set, exactly as the `_elab_sups` column. -/

theorem gidneyFirst_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args m)) 3 := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show SupLen lenv aenv off [] deps
    (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args m)) 3
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX, FormalRV.QParam.elab_CX]
  exact ⟨_, rfl, rfl⟩

theorem gidneyInterior_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" args m)) 4 := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyInterior_defines
  show SupLen lenv aenv off [] deps
    (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" args m)) 4
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 4) eenv hfind args hm, hbody,
    show f + 4 = f+1+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX, FormalRV.QParam.elab_CX]
  exact ⟨_, rfl, rfl⟩

/-- ⚠ Same `3·(i−1)+2` truncation guard as `gidneyLast_elab_cost`: the incoming-carry `CX` is
    emitted only where `i ≠ 0`, so the count is `2` at every `i ≥ 1` and `1` at `i = 0`.  The
    hypothesis IS the guard — the `n = 1` degeneracy `measAdder_W` excludes is visible on the
    operation column too. -/
theorem gidneyLast_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (hi : iE.eval eenv aenv ≠ 0) (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] m)) 2 := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyLast_defines
  show SupLen lenv aenv off [] deps
    (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" [iE] m)) 2
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody,
    show f + 3 = f+1+1+1 from rfl]
  refine SupLen_seq (ka := 1) (kb := 1) ⟨_, rfl, rfl⟩
    (sup_elab_ite_pos eenv lenv (f+1) _ _ _ ?_ (k := 1) ⟨_, rfl, rfl⟩)
  show (iE.eval eenv aenv != 0) = true
  simp [hi]

theorem finalCxCascade_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (nv : Nat) (hnE : nE.eval eenv aenv = nv)
    (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] m)) (nv * 1) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := finalCxCascade_defines
  show SupLen lenv aenv off [] deps
    (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] m)) (nv * 1)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show SupLen lenv aenv off [] deps (FormalRV.QParam.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)) (nv * 1)
  rw [Nat.sub_zero, hnE]
  exact SupLen_unrollAsc_const lenv aenv off [] deps 1 (fun k => ⟨_, rfl, rfl⟩) nv

/-- **★ THE X-BASIS MEASURED AND-UNCOMPUTE RELEASE IS SIX OPERATIONS** — `H`, `measure`, and the
    four cells of the `cif` body (`X`, `CZ`, `X`, `X`).  ⚠ It is `cliff 7` on the COST column
    (`release_elab_cost`, §R2): `Circ.costN?` charges `crzCost 0 = 3` for the `CZ` and
    `Layering.opSupports` emits ONE entry for it, because it is one NODE.  The two columns count
    different things; `14n − 6` coinciding with the `cliff` field is arithmetic, not identity.

    ⚠ 2026-08-18 — stated on `measure c s ⨾ cif s …`, `s` ABSTRACT (the record slot the lowering
    honours).  The count `6` is UNCHANGED and re-measured: `opSupports` emits one entry per NODE and
    the node COUNT of the cell did not move — only the index the `measure`/`cif` pair names. -/
theorem release_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c s : GExpr)
    (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))) 6 := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_measure,
    FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X, FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz]
  exact ⟨_, rfl, rfl⟩

theorem gidneyMeasLastRev_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (hi : iE.eval eenv aenv ≠ 0)
    (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] m)) 7 := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show SupLen lenv aenv off [] deps
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] m)) 7
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine SupLen_seq (ka := 1) (kb := 6)
    (sup_elab_ite_pos eenv lenv (f+7) _ _ _ ?_ (k := 1) ⟨_, rfl, rfl⟩)
    (release_elab_len eenv lenv f _ _ _ _ _ _)
  show (iE.eval eenv aenv != 0) = true
  simp [hi]

theorem gidneyMeasInteriorRev_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" args m)) 9 := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasInteriorRev_defines
  show SupLen lenv aenv off [] deps
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" args m)) 9
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 11) eenv hfind args hm, hbody,
    show f + 11 = f+8+1+1+1 from rfl]
  exact SupLen_seq (ka := 1) (kb := 8) ⟨_, rfl, rfl⟩
    (SupLen_seq (ka := 1) (kb := 7) ⟨_, rfl, rfl⟩
      (SupLen_seq (ka := 1) (kb := 6) ⟨_, rfl, rfl⟩
        (release_elab_len eenv lenv f _ _ _ _ _ _)))

theorem gidneyMeasFirstRev_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args m)) 8 := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show SupLen lenv aenv off [] deps
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args m)) 8
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  exact SupLen_seq (ka := 1) (kb := 7) ⟨_, rfl, rfl⟩
    (SupLen_seq (ka := 1) (kb := 6) ⟨_, rfl, rfl⟩
      (release_elab_len eenv lenv f _ _ _ _ _ _))

/-- **★★ THE FORWARD PROPAGATION LOOP**, at an ABSTRACT trip count `j + 1`: head `gidneyFirst`
    (3 operations), tail `gidneyInterior` (4).  `1 ≤ trips` is load-bearing exactly as in
    `gidneyForwardProp_elab_cost` — at zero trips there is no head to charge. -/
theorem gidneyForwardProp_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1)
    (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] m)) (3 + j * 4) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show SupLen lenv aenv off [] deps
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] m)) (3 + j * 4)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show SupLen lenv aenv off [] deps (FormalRV.QParam.unrollAsc
      (fun k => elabAt genv aenv (f+6) (("i", (0:Nat) + k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
          (Circ.call "gidneyFirst" [] MapExpr.idM)))
      (mE.eval eenv aenv - 0)) (3 + j * 4)
  rw [hmE, Nat.sub_zero]
  refine SupLen_unrollAsc_head_rest lenv aenv off [] deps 3 4 ?_ ?_ j
  · exact sup_elab_ite_neg _ lenv (f+5) _ _ _ rfl
      (gidneyFirst_elab_len (("i", (0:Nat) + 0) :: eenv) lenv (f+1) _ _ rfl off deps)
  · intro k
    exact sup_elab_ite_pos _ lenv (f+5) _ _ _ rfl
      (gidneyInterior_elab_len (("i", (0:Nat) + (k+1)) :: eenv) lenv f _ _ rfl off deps)

theorem gidneyForward_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2)
    (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] m)) (3 + j * 4 + 2) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show SupLen lenv aenv off [] deps
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] m)) (3 + j * 4 + 2)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine SupLen_seq (ka := 3 + j * 4) (kb := 2)
    (gidneyForwardProp_elab_len eenv lenv f _ _ rfl j ?_ off deps)
    (gidneyLast_elab_len eenv lenv (f+4) _ _ rfl ?_ off deps)
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega
  · show nE.eval eenv aenv - 1 ≠ 0
    rw [hnE]; omega

theorem gidneyMeasReverse_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2)
    (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] m))
      (7 + (j * 9 + 8)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show SupLen lenv aenv off [] deps
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] m)) (7 + (j*9+8))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  -- ⚠ Same TIME-ORDER slot reallocation as `gidneyMeasReverse_elab_cost`'s `hloop` (§R2): the
  -- interior cell is handed `cb + 1 + k`, not `cb`.  The operation COUNT is index-blind
  -- (`opSupports` emits one entry per NODE), so `j * 9` is unmoved — measured, not argued.
  have hloop :
      SupLen lenv aenv off [] deps
        (elabAt genv aenv (f + 13) eenv
          (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
               GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1))
                         (.var "k")] MapExpr.idM))) (j * 9) := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.QParam.elab_forRange]
    show SupLen lenv aenv off [] deps (FormalRV.QParam.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv) _)
        (nE.eval eenv aenv - 2 - 0)) (j * 9)
    rw [hnE]
    show SupLen lenv aenv off [] deps (FormalRV.QParam.unrollAsc _ j) (j * 9)
    exact SupLen_unrollAsc_const lenv aenv off [] deps 9
      (fun k => gidneyMeasInteriorRev_elab_len _ lenv f _ _ rfl off deps) j
  refine SupLen_seq (ka := 7) (kb := j * 9 + 8)
    (gidneyMeasLastRev_elab_len eenv lenv (f+4) _ _ _ rfl ?_ off deps)
    (SupLen_seq (ka := j * 9) (kb := 8) hloop
      (gidneyMeasFirstRev_elab_len eenv lenv (f+2) _ _ rfl off deps))
  show nE.eval eenv aenv - 1 ≠ 0
  rw [hnE]; omega

/-- **★★★★★ THE MEASURED ADDER EMITS EXACTLY `14n − 6` OPERATIONS, AT ABSTRACT `n ≥ 2`** — on the
    elaborate, at abstract elaboration and cost environments, abstract `embed` offset and abstract
    classical-dependency set.  `(3 + 4(n−2) + 2)` forward, `n` cascade, `7 + 9(n−2) + 8` measured
    reverse. -/
theorem measAdderProg_elab_len {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2) (off : Nat) (deps : List Nat) :
    SupLen lenv aenv off [] deps
      (elabAt genv aenv (f + 19) eenv measAdder) (14 * (j + 2) - 6) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show SupLen lenv aenv off [] deps
    (elabAt genv aenv (f + 18 + 1) eenv
      (Circ.call "gidneyAddMeasured"
        [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] MapExpr.idM))
    (14 * (j + 2) - 6)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  have h := SupLen_seq (ka := 3 + j * 4 + 2) (kb := (j + 2) * 1 + (7 + (j * 9 + 8)))
    (gidneyForward_elab_len eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn off deps)
    (SupLen_seq (ka := (j + 2) * 1) (kb := 7 + (j * 9 + 8))
      (finalCxCascade_elab_len eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn off deps)
      (gidneyMeasReverse_elab_len eenv lenv f (GExpr.var "n")
        (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) MapExpr.idM rfl j hn off deps))
  have e : 3 + j * 4 + 2 + ((j + 2) * 1 + (7 + (j * 9 + 8))) = 14 * (j + 2) - 6 := by omega
  exact e ▸ h

/-- The operation count at the SHIPPED fuel and in `measAdder_W`'s own vocabulary — and in the
    `some L` form, so the `isSome` guard is carried rather than assumed. -/
theorem measAdder_elab_supports_len (env : VarEnv) (hn : 2 ≤ nOf env) :
    ∃ L : List (Bool × List Nat),
      opSupports env [] 0 [] [] (elabProg env) = some L
        ∧ L.length = 14 * nOf env - 6 := by
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  rw [hj]
  exact measAdderProg_elab_len env env 5 j hj 0 []

/-- **★★★★★ CONJUNCT 3 OF `measAdder_R_depth`, DISCHARGED** — `14n − 6` operations, ∀-parametric
    in `dim` and `env`, at every `W`-admitted point.  This is EXACTLY the `ho` hypothesis of
    `measAdder_R_depth_of_depth_and_ops` (§R7). -/
theorem measAdder_R_depth_ops (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env) :
    (opWires env [] (elabProg env)).length = 14 * nOf env - 6 := by
  obtain ⟨L, hL, hLlen⟩ := measAdder_elab_supports_len env hw.1
  show ((FormalRV.Shor.Program.Layering.supportsOf env [] (elabProg env)).map Prod.snd).length = _
  rw [List.length_map]
  show ((opSupports env [] 0 [] [] (elabProg env)).getD []).length = _
  rw [hL]
  exact hLlen

-- ⚠ **ATTRIBUTABLE NEGATIVE CONTROL, MOVED 2026-08-16** — `measAdder_ops_at_width_one` /
-- `measAdder_ops_false_at_width_one` (the walk emits `16` at `n = 1`, not `14·1 − 6 = 8`) are LIMB 3
-- of the repaired `measAdder_N_false_at` and now live in `FormalRV/QParamSpec/MeasAdder.lean` §5c.

/-- ★ TYPE-LEVEL PIN: this is EXACTLY the `ho` hypothesis of `measAdder_R_depth_of_depth_and_ops`,
    not a lookalike. -/
theorem ho_discharged :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      (opWires env [] (elabProg env)).length = 14 * nOf env - 6 :=
  measAdder_R_depth_ops

/-- ★ **AND `ho` IS NOT VACUOUS EITHER** — spent at the `W` witness, with the numeral written out.
    `14 · 2 − 6 = 22`, MEASURED (`opWires.length` is 16 / 22 / 36 / 50 / 64 at `n = 1..5`, so `22`
    is the `n = 2` entry and the `n = 1` entry is NOT `14 · 1 − 6 = 8` — which is limb 3 of
    `measAdder_N_false_at`, and the reason `2 ≤ n` is load-bearing on this column).  See §R4b. -/
theorem measAdder_R_depth_ops_at_the_admitted_point :
    (opWires [("n", 2)] [] (elabProg [("n", 2)])).length = 22 :=
  measAdder_R_depth_ops 8 [("n", 2)] measAdder_W_inhabited

/-- **★★★ WHAT REMAINS OF `hRdepth` AFTER §R7 AND §R9: ONE EQUATION.**  Conjunct 1 (the `isSome`
    non-vacuity guard) is `measAdder_R_depth_supports`; conjunct 3 (the `14n − 6` operation count)
    is `measAdder_R_depth_ops`.  The ASAP depth `12n − 5` is the only thing left. -/
theorem measAdder_R_depth_of_depth
    (hd : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      circDepth env [] (elabProg env) = 12 * nOf env - 5) :
    measAdder_R_depth :=
  measAdder_R_depth_of_depth_and_ops hd measAdder_R_depth_ops

/-- ★★ …and the record accepts it: `measAdderSpec` with `hRdepth` reduced to the single ASAP-depth
    equation, all other resource slots supplied. -/
noncomputable def measAdderSpec_ofDepthEq
    (hS : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env)
    (hd : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      circDepth env [] (elabProg env) = 12 * nOf env - 5)
    (hRspace : measAdder_R_space)
    (hNmoves : measAdder_N_moves) :
    GadgetSpec :=
  measAdderSpec_fourSlotsFilled hS hA (measAdder_R_depth_of_depth hd) hRspace hNmoves

#print axioms SupLen_seq
#print axioms SupLen_unrollAsc_const
#print axioms SupLen_unrollAsc_head_rest
#print axioms release_elab_len
#print axioms gidneyForwardProp_elab_len
#print axioms gidneyMeasReverse_elab_len
#print axioms measAdderProg_elab_len
#print axioms measAdder_elab_supports_len
#print axioms measAdder_R_depth_ops
#print axioms ho_discharged
#print axioms measAdder_R_depth_ops_at_the_admitted_point
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_ops_at_the_admitted_point
#print axioms measAdder_R_depth_of_depth
#print axioms measAdderSpec_ofDepthEq

#verify_clean FormalRV.Examples.MeasAdder.Spec.SupLen_seq
#verify_clean FormalRV.Examples.MeasAdder.Spec.SupLen_unrollAsc_const
#verify_clean FormalRV.Examples.MeasAdder.Spec.SupLen_unrollAsc_head_rest
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyFirst_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyInterior_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyLast_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.finalCxCascade_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.release_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasLastRev_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasInteriorRev_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasFirstRev_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyForwardProp_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyForward_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasReverse_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderProg_elab_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_elab_supports_len
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_ops
#verify_clean FormalRV.Examples.MeasAdder.Spec.ho_discharged
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_of_depth
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderSpec_ofDepthEq

end FormalRV.Examples.MeasAdder.Spec
