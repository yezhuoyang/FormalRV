import FormalRV.Examples.Grover.GadgetSpec.GroundLowering

/-!
# Grover spec: the read-off and the cost column

This part first shows that the two spellings of the Born read-off agree: `recProj` is Hermitian and
idempotent (`recProj_herm`, `recProj_idem`), so `Tr(P ρ)` equals `Tr(P ρ Pᴴ)`
(`readsProb_eq_born_sandwich`). It then computes the cost of the elaborate with `Circ.costN?`:
`andChain_cost`, `mcz_cost` for both branches of its compile-time `ite`, the band, oracle and diffusion
costs, `costN_env_irrel` on a ground elaborate, and `grover_R_count_holds`, which discharges
`grover_R_count` for every `k` and `s`.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisCostAlgebra
open FormalRV.QParamSpec.BasisZeroAt

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)

/-! ## §12. The read-off is one object — `Tr(P ρ)` and `Tr(P ρ Pᴴ)` merged

**A DIVERGENCE FROM §1 DJ, FOUND BY COMPARING THE TWO SPEC FILES, AND CLOSED HERE.**

The two exercises spell the Born read-off differently:

| | §1 DJ | §2 Grover |
|---|---|---|
| projector | `List.prod` of `proj … false` | `foldl` of `proj … (s.testBit i)` |
| read-off | `Tr(P ρ Pᴴ)`, then `.re` | `Tr(P ρ)`, stays in ℂ |

`NORM.md`: *"if two evaluators disagree, that is a defect to close, not a distinction to
maintain."*  They do NOT disagree — but the reason is a THEOREM, and nothing in the tree stated it:
`P` is Hermitian and idempotent, so `Pᴴ P = P` and cyclicity of the trace collapses the sandwich.

**`readsProb_eq_born_sandwich` is that theorem**, and `readsProb_one` closes the loop to the
SHIPPED one-wire read-off `CircBornRail.outcomeProb` — the exact counterpart of
`FormalRV.Examples.DJ.Spec.probAllRecordsZero_one`.  ⇒ §2's `readsProb` is an EXTENSION of the canonical
read-off, not a second one, and that is now compiled rather than asserted.

§3's docstring already CLAIMED `recProj` "is itself a projector".  That was prose; §12.2 is the
same sentence as theorems, and `readsProb`'s agreement with the canonical read-off depends on it.

Two imports were added for this and for nothing else: `FormalRV.Core.UComUnitary`
(`pad_u_conjTranspose`) and the shipped Born rail `…Semantics.Measured.CircBornRail`.  The second
is the point — connecting to the shipped read-off is what "one semantics" means here.
-/

-- `ᴴ` is SCOPED notation in `Matrix`, and this file does not open it above.  §12 only.
open Matrix

/-! #### §12.1 A computational-basis projector is HERMITIAN and IDEMPOTENT -/

/-! #### §12.2 Grover's `recProj` really IS a projector — the docstring's claim, compiled

`Grover.lean` §3 says of `recProj`: *"A product of computational-basis projectors at DISTINCT
wires, so it is itself a projector."*  That is PROSE.  Everything below is that sentence made into
theorems, because `readsProb`'s agreement with the shipped Born read-off DEPENDS on it. -/

theorem recProj_succ (dim rec n s : Nat) :
    recProj dim rec (n + 1) s = recProj dim rec n s * proj (rec + n) dim (s.testBit n) := by
  show (List.range (n + 1)).foldl _ 1 = _
  rw [List.range_succ, List.foldl_append]
  rfl

/-- The band projector commutes with any single-wire projector OFF the band. -/
theorem recProj_comm (dim rec s q : Nat) (b : Bool) : ∀ n, (∀ i, i < n → rec + i ≠ q) →
    recProj dim rec n s * proj q dim b = proj q dim b * recProj dim rec n s := by
  intro n
  induction n with
  | zero =>
      intro _
      show (1 : Square dim) * _ = _ * (1 : Square dim)
      rw [Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
      intro hne
      rw [recProj_succ, Matrix.mul_assoc,
        show proj (rec + k) dim (s.testBit k) * proj q dim b
            = proj q dim b * proj (rec + k) dim (s.testBit k) from
          pad_u_disjoint_comm' dim (rec + k) q _ _ (hne k (by omega)),
        ← Matrix.mul_assoc, ih (fun i hi => hne i (by omega)), Matrix.mul_assoc]

theorem recProj_herm (dim rec s : Nat) : ∀ n, (recProj dim rec n s)ᴴ = recProj dim rec n s := by
  intro n
  induction n with
  | zero => show (1 : Square dim)ᴴ = 1; rw [Matrix.conjTranspose_one]
  | succ k ih =>
      rw [recProj_succ, Matrix.conjTranspose_mul, ih, BaseUCom.proj_conjTranspose]
      exact (recProj_comm dim rec s (rec + k) (s.testBit k) k (fun i hi => by omega)).symm

theorem recProj_idem (dim rec s : Nat) : ∀ n,
    recProj dim rec n s * recProj dim rec n s = recProj dim rec n s := by
  intro n
  induction n with
  | zero => show (1 : Square dim) * 1 = 1; rw [Matrix.one_mul]
  | succ k ih =>
      have hc := recProj_comm dim rec s (rec + k) (s.testBit k) k (fun i hi => by omega)
      rw [recProj_succ]
      calc recProj dim rec k s * proj (rec + k) dim (s.testBit k)
              * (recProj dim rec k s * proj (rec + k) dim (s.testBit k))
          = recProj dim rec k s * (proj (rec + k) dim (s.testBit k) * recProj dim rec k s)
              * proj (rec + k) dim (s.testBit k) := by
            simp only [Matrix.mul_assoc]
        _ = recProj dim rec k s * recProj dim rec k s
              * (proj (rec + k) dim (s.testBit k) * proj (rec + k) dim (s.testBit k)) := by
            rw [← hc]; simp only [Matrix.mul_assoc]
        _ = recProj dim rec k s * proj (rec + k) dim (s.testBit k) := by
            rw [ih, BaseUCom.proj_mul_proj]

/-! #### §12.3 The merge — `Tr(P ρ)` and `Tr(P ρ Pᴴ)` are the same number -/

/-- **ONE READ-OFF, TWO SPELLINGS.**  §2 Grover's `readsProb` is `Tr(P ρ)`; §1 DJ's
    `probAllRecordsZero` is `(Tr(P ρ Pᴴ)).re`.  They are the same object, and this is why: `P` is
    Hermitian and idempotent, so `Pᴴ P = P` and cyclicity collapses the sandwich.

    Without this the exercise suite would carry TWO Born read-offs for one quantity — the exact
    shape `NORM.md` forbids ("if two evaluators disagree, that is a defect to close, not a
    distinction to maintain").  Nothing in the tree stated it; the agreement was PROSE. -/
theorem readsProb_eq_born_sandwich (dim rec n s : Nat) (ρ : DensityMat dim) :
    readsProb dim rec n s ρ
      = Matrix.trace (recProj dim rec n s * ρ * (recProj dim rec n s)ᴴ) := by
  show Matrix.trace (recProj dim rec n s * ρ) = _
  rw [Matrix.trace_mul_comm (recProj dim rec n s * ρ) ((recProj dim rec n s)ᴴ),
    ← Matrix.mul_assoc, recProj_herm, recProj_idem]

/-- …and therefore the shipped one-wire read-off `CircBornRail.outcomeProb` agrees with Grover's at
    a single record wire, exactly as `FormalRV.Examples.DJ.Spec.probAllRecordsZero_one` does for DJ.  This
    is the evidence that §2's `readsProb` is an EXTENSION of the canonical read-off and not a
    second one. -/
theorem readsProb_one (dim r : Nat) (s : Nat) (ρ : DensityMat dim) :
    (readsProb dim r 1 s ρ).re
      = FormalRV.Shor.ProgramAdapters.CircBornRail.outcomeProb dim ρ r (s.testBit 0) := by
  rw [readsProb_eq_born_sandwich]
  show (Matrix.trace (recProj dim r 1 s * ρ * (recProj dim r 1 s)ᴴ)).re = _
  rw [show recProj dim r 1 s = proj (r + 0) dim (s.testBit 0) from by
    rw [recProj_succ]; show (1 : Square dim) * _ = _; rw [Matrix.one_mul]]
  simp [FormalRV.Shor.ProgramAdapters.CircBornRail.outcomeProb]

#verify_clean FormalRV.Examples.Grover.Spec.recProj_succ
#verify_clean FormalRV.Examples.Grover.Spec.recProj_comm
#verify_clean FormalRV.Examples.Grover.Spec.recProj_herm
#verify_clean FormalRV.Examples.Grover.Spec.recProj_idem
#verify_clean FormalRV.Examples.Grover.Spec.readsProb_eq_born_sandwich
#verify_clean FormalRV.Examples.Grover.Spec.readsProb_one



/-! ## §13. `R` — the cost column.  `grover_R_count` is discharged (`§13.7`)

**The RESOURCE path, and it stays independent**: nothing in this section mentions `BaseCom`,
`c_eval` or a matrix, exactly as §5 requires.  It is `Circ.costN?`, the shipped walk, on the
ELABORATE — the rail the module doc's residual (a) identifies as the dischargeable one.  The end of it,
`grover_R_count_holds`, is UNCONDITIONAL: no hypothesis beyond `2 ≤ n`, ∀ `k` (including `k = 0`),
∀ marked string `s`, ∀ ancilla and record base.

The pieces that are NOT routine, in the order they compose:

  * `cost_reverse` — **cost is invariant under `Circ.reverse` on the fragment the uncompute lives
    in.**  `elab_inv` is elaborate-THEN-reverse, so `mcz`'s uncompute reaches the cost walk as a
    REVERSED term, and `reverse` swaps `seq` operands — so this is exactly commutativity of `Cost`
    `+`, which is why it is a theorem and not a `rfl`.
  * `cost_unrollAsc_const` / `cost_unrollAsc_maskIf` — the cost of an unrolled loop at abstract trip
    count, in the `unrollAsc` form `elabAt` actually produces: the first for a CONSTANT cell, the
    second for a cell a compile-time predicate switches on and off, whose answer is a `filter`
    length — which is literally `zeroBits`.
  * `andChain_cost` — **the AND chain costs `n − 2` Toffoli at abstract `n`.**  One `CCX` seed
    plus `n − 3` loop cells.  ℕ-truncation is load-bearing: `1 + (n − 3) = n − 2` needs `3 ≤ n`,
    which is exactly the branch `mcz`'s `ite` sends us down.
  * `mcz_cost` — **one closed form covers BOTH branches of the compile-time `ite`.**  At
    `n ≥ 3` the chain, the phase kick and the `.inv` are all live; at `n = 2` the `ite` erases the
    chain entirely and `2(n−2) = 0` by the SAME truncation.  That the two meet is a theorem, not a
    convention — and it is why `groverCost`'s `4k(n−2)` needs no side condition at `n = 2`.
  * `costN_env_irrel` — **the cost walk does not read the environment on a GROUND elaborate.**
    Forced by the `k`-loop, which elaborates its body under `("t", j) :: env` while the cost is read
    at the OUTER `env` — the same two-environment split the `W` column hit at `toBaseCom`.  It is
    not a workaround: it says the RESOURCE reading of an elaborated program is a property of the
    term alone, which is precisely what lets `R` be an independent column.

§7's five `#guard` pins remain INSTANTIATION, which the norm says is never the claim; they are now
redundant with `grover_R_count_holds` and are kept only as a cheap regression tripwire.
This section does NOT touch `grover_R_count_symbolic`: the two are different statements about
different objects — the concrete walk on the ELABORATE versus a single `CostExpr` witnessing it
symbolically — and nothing here makes the latter true.  The latter is proved in
`FormalRV/Examples/Grover/SClose.lean` §8 (`grover_R_holds`), by re-walking the symbolic object
with the same fold lemmas.
-/

/-! #### §13.1-§13.3a The cost algebra moved out — `Basis/CostAlgebra.lean`

It was never about Grover.  `Cost` arithmetic, cost-under-`reverse`, the loop folds, `popcN`
and the `call -> forRange` descent are general, and four `Arithmetic/Corpus` files plus
`Basis/PopcountCostBasis.lean` already depended on them THROUGH this file.  They are opened
above, so every use below reads exactly as it did. -/


/-- **THE AND CHAIN COSTS `n − 2` TOFFOLI**, at abstract `n` — one `CCX` seed plus `n − 3` loop
    cells.  ℕ-truncation is load-bearing: at `n = 3` the loop is empty and `1 + 0 = n − 2`; the
    identity `1 + (n − 3) = n − 2` needs `3 ≤ n`, which is exactly where `mcz`'s `ite` sends us. -/
theorem andChain_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr)
    (hn : 3 ≤ nE.eval env aenv) :
    (elabAt groverGenv aenv (f + 4) env
        (Circ.call "andChain" [nE, ancE] MapExpr.idM)).costN? 0 env aenv
      = some { t := 7 * (nE.eval env aenv - 2), toff := nE.eval env aenv - 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show (elabAt groverGenv aenv (f + 1 + 1 + 1 + 1) env
    (Circ.call "andChain" [nE, ancE] MapExpr.idM)).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show (elabAt groverGenv aenv (f + 1 + 1 + 1) env
    (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
      ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX, FormalRV.QParam.elab_forRange]
  -- `g` must be given EXPLICITLY: `rw` cannot infer the cell family from the hypothesis alone.
  have hloop := cost_unrollAsc_const env aenv 0 ({ t := 7, toff := 1 } : Cost)
    (g := fun k => elabAt groverGenv aenv (f + 1)
      (("j", (GExpr.lit 1).eval env aenv + k) :: env)
      (Circ.CCX ((GExpr.var "j").add (.lit 1))
        (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
        ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))
    (fun k => by simp only []; rw [FormalRV.QParam.elab_CCX]; rfl)
  show (match (Circ.CCX (.lit _) (.lit _) (.lit _)).costN? 0 env aenv,
          (FormalRV.QParam.unrollAsc _ _).costN? 0 env aenv with
        | some x, some y => some (x + y) | _, _ => none) = _
  rw [hloop]
  show (match some ({ t := 7, toff := 1 } : Cost), some _ with
        | some x, some y => some (x + y) | _, _ => none) = _
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq, nexpr_eval]
  omega

#verify_clean FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq
#verify_clean FormalRV.QParamSpec.BasisCostAlgebra.cost_add_comm
#verify_clean FormalRV.Shor.Program.GateLang.cost_zero_add
#verify_clean FormalRV.QParamSpec.BasisCostAlgebra.cost_reverse
#verify_clean FormalRV.QParamSpec.BasisCostAlgebra.cRev_unrollAsc
#verify_clean FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const
#verify_clean FormalRV.Examples.Grover.Spec.andChain_cost


/-! #### §13.4 Sequencing, and `mcz`'s cost — the compile-time `ite` and the uncompute -/

/-- The AND chain's elaborate is in the fragment `cost_reverse` covers. -/
theorem andChain_elab_cRev (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr) :
    cRev (elabAt groverGenv aenv (f + 4) env
      (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show cRev (elabAt groverGenv aenv (f + 1 + 1 + 1 + 1) env
    (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show cRev (elabAt groverGenv aenv (f + 1 + 1 + 1) env
    (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
      ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))) = true
  rw [FormalRV.QParam.elab_seq]
  simp only [cRev, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [FormalRV.QParam.elab_CCX]; rfl
  · rw [FormalRV.QParam.elab_forRange]
    exact cRev_unrollAsc (fun j => by rw [FormalRV.QParam.elab_CCX]; rfl) _

/-- **`mcz`'s COST AT ABSTRACT `n`, UNCOMPUTE INCLUDED — ONE FORMULA FOR `n ≥ 2`.**

    `2(n−2)` Toffoli — the chain and its reverse — and `3` Clifford for the phase kick, which is a
    `ctrl`-`Rz` at `k = 0`, i.e. `crzCost 0 = { cliff := 3 }`.

    **The two branches of the compile-time `ite` are proved SEPARATELY and meet in ONE closed
    form.**  At `n = 2` there is no chain, no ancilla and no `.inv` — the `CZ 0 1` branch — and
    `2(n−2) = 0` by the same ℕ-truncation that `groverCost`'s `4k(n−2)` relies on.  At `n ≥ 3` the
    chain, its `.inv`, and the phase kick are all live.  That one expression covers both branches
    is a THEOREM here, not a convention.

    The uncompute costs the same as the chain by `cost_reverse`, NOT by assumption: `elab_inv` is
    elaborate-THEN-reverse, so the uncompute reaches the cost walk as a genuinely reversed term. -/
theorem mcz_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr)
    (hn : 2 ≤ nE.eval env aenv) :
    (elabAt groverGenv aenv (f + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)).costN? 0 env aenv
      = some { t := 14 * (nE.eval env aenv - 2), toff := 2 * (nE.eval env aenv - 2),
               cliff := 3 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  show (elabAt groverGenv aenv (f + 8 + 1) env
    (Circ.call "mcz" [nE, ancE] MapExpr.idM)).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 8) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show (elabAt groverGenv aenv (f + 7 + 1) env
    (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
      (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
        ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
              (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
            (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
        ⨾ Circ.callRev "andChain"
            [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
      (Circ.CZ (.lit 0) (.lit 1)))).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_ite]
  by_cases hb : (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))).eval env aenv = true
  · -- ── `n ≥ 3`: the chain, the phase kick, and the uncompute ──
    have hn3 : 3 ≤ nE.eval env aenv := by
      have h0 : (nE.eval env aenv - 2) ≠ 0 := by
        simpa [GPred.eval, nexpr_eval] using hb
      omega
    have hlit : (GExpr.lit (nE.eval env aenv)).eval env aenv = nE.eval env aenv := rfl
    rw [if_pos hb, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    -- the chain, at the fuel the two `elab_seq` steps leave it
    have hA : (elabAt groverGenv aenv (f + 6) env
        (Circ.call "andChain" [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)]
          MapExpr.idM)).costN? 0 env aenv
        = some { t := 7 * (nE.eval env aenv - 2), toff := nE.eval env aenv - 2 } := by
      have := andChain_cost aenv env (f + 2) (.lit (nE.eval env aenv))
        (.lit (ancE.eval env aenv)) (by rw [hlit]; exact hn3)
      rw [hlit] at this
      exact this
    -- the uncompute: `cost_reverse` on the elaborate of the FORWARD call, at the SAME fuel.
    -- THE FUEL SHIFTED BY ONE WHEN `.inv` WENT AWAY, and the offsets below record it.  The old
    -- `elab_inv` was a CONSTRUCTOR step: it consumed a fuel level (`f+1 ↦ f`) because the node was
    -- a node.  `elab_callRev` peels a NAME, and the call underneath is elaborated at the fuel the
    -- reversed call had — so both helpers are now instantiated one level higher.
    have hC : (elabAt groverGenv aenv (f + 5) env
        (Circ.callRev "andChain"
          [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)] MapExpr.idM)).costN? 0
          env aenv
        = some { t := 7 * (nE.eval env aenv - 2), toff := nE.eval env aenv - 2 } := by
      rw [FormalRV.QParam.elab_callRev groverGenv aenv _ env rfl,
        cost_reverse env aenv _ 0 (andChain_elab_cRev aenv env (f + 1) _ _)]
      have := andChain_cost aenv env (f + 1) (.lit (nE.eval env aenv))
        (.lit (ancE.eval env aenv)) (by rw [hlit]; exact hn3)
      rw [hlit] at this
      exact this
    -- the phase kick: a `ctrl` over `Rz _ 0`, i.e. `crzCost 0`
    have hB : (elabAt groverGenv aenv (f + 5) env
        (Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
            (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
          (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1))))).costN? 0 env aenv
        = some ({ cliff := 3 } : Cost) := rfl
    rw [cost_seq hA (cost_seq hB hC)]
    simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
    exact ⟨by omega, by omega, trivial, trivial, trivial⟩
  · -- ── `n = 2`: the `ite` erases the chain, and `2(n−2) = 0` ──
    have hn2 : nE.eval env aenv = 2 := by
      have h0 : (nE.eval env aenv - 2) = 0 := by
        simpa [GPred.eval, nexpr_eval] using hb
      omega
    rw [if_neg hb, hn2]
    rfl

/-! #### §13.5 The bands: uniform, and the `s`-dependent X-mask -/

/-- An `H`-layer over `[0,n)` costs `n` Clifford. -/
theorem hBand_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE : GExpr) :
    (elabAt groverGenv aenv (f + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).costN? 0 env aenv
      = some { cliff := nE.eval env aenv } := by
  rw [FormalRV.QParam.elab_forRange,
    cost_unrollAsc_const env aenv 0 ({ cliff := 1 } : Cost)
      (g := fun k => elabAt groverGenv aenv (f + 1)
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) (Circ.H (.var "i")))
      (fun k => rfl)]
  simp [nexpr_eval]

/-- An `X`-layer over `[0,n)` costs `n` Clifford. -/
theorem xBand_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE : GExpr) :
    (elabAt groverGenv aenv (f + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))).costN? 0 env aenv
      = some { cliff := nE.eval env aenv } := by
  rw [FormalRV.QParam.elab_forRange,
    cost_unrollAsc_const env aenv 0 ({ cliff := 1 } : Cost)
      (g := fun k => elabAt groverGenv aenv (f + 1)
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) (Circ.X (.var "i")))
      (fun k => rfl)]
  simp [nexpr_eval]

-- The X-mask is the ONE place `R` depends on the marked string.

/-- A band whose cell is present or absent per a compile-time predicate costs the NUMBER OF
    CELLS THE PREDICATE ADMITS — the `filter`-length form, which is exactly `zeroBits`. -/
theorem cost_unrollAsc_maskIf (env : VarEnv) (aenv : ArrEnv) (p : Nat → Bool) {g : Nat → Circ}
    (hg : ∀ k, (g k).costN? 0 env aenv
      = some (if p k then ({} : Cost) else { cliff := 1 })) :
    ∀ m, (FormalRV.QParam.unrollAsc g m).costN? 0 env aenv
      = some { cliff := ((List.range m).filter (fun i => ! p i)).length } := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [FormalRV.QParam.unrollAsc_succ]
      show (match (FormalRV.QParam.unrollAsc g k).costN? 0 env aenv, (g k).costN? 0 env aenv with
            | some x, some y => some (x + y) | _, _ => none) = _
      rw [ih, hg k, List.range_succ, List.filter_append]
      by_cases hp : p k = true
      · simp [hp, cost_add_eq]
      · simp [hp, cost_add_eq]

/-- **THE X-MASK COSTS `zeroBits s n`** — one `X` on every low bit of `s` that is ZERO, and
    nothing on the bits that are one.  This is the ONLY point at which Grover's resource line
    depends on the marked string, which is why `groverCost` carries `s` at all. -/
theorem xMask_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE : GExpr) (sv : Nat) :
    (elabAt groverGenv aenv (f + 3) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.ite (GPred.testBit (.lit sv) (.var "i")) Circ.skip
            (Circ.X (.var "i"))))).costN? 0 env aenv
      = some { cliff := zeroBits sv (nE.eval env aenv) } := by
  rw [FormalRV.QParam.elab_forRange,
    cost_unrollAsc_maskIf env aenv (fun k => sv.testBit k)
      (g := fun k => elabAt groverGenv aenv (f + 2)
        (("i", (GExpr.lit 0).eval env aenv + k) :: env)
        (Circ.ite (GPred.testBit (.lit sv) (.var "i")) Circ.skip (Circ.X (.var "i"))))
      (fun k => by
        simp only []
        rw [FormalRV.QParam.elab_ite]
        by_cases hk : sv.testBit k = true
        · rw [if_pos (show (GPred.testBit (GExpr.lit sv) (GExpr.var "i")).eval
              (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv = true from by
              simpa [GPred.eval, nexpr_eval] using hk), if_pos hk]
          rfl
        · rw [if_neg (show ¬ (GPred.testBit (GExpr.lit sv) (GExpr.var "i")).eval
              (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv = true from by
              simpa [GPred.eval, nexpr_eval] using hk), if_neg hk]
          rfl)]
  simp [nexpr_eval, zeroBits]

/-! #### §13.6 Oracle and diffusion -/

/-- **THE ORACLE'S COST**: two X-masks and one `mcz`. -/
theorem groverOracle_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE sE ancE : GExpr)
    (hn : 2 ≤ nE.eval env aenv) :
    (elabAt groverGenv aenv (f + 12) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)).costN? 0 env aenv
      = some { t := 14 * (nE.eval env aenv - 2), toff := 2 * (nE.eval env aenv - 2),
               cliff := 2 * zeroBits (sE.eval env aenv) (nE.eval env aenv) + 3 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines
  show (elabAt groverGenv aenv (f + 11 + 1) env
    (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show (elabAt groverGenv aenv (f + 10 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
        (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
          (Circ.X (.var "i")))
      ⨾ Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
          (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
            (Circ.X (.var "i"))))).costN? 0 env aenv = _
  have hlit : (GExpr.lit (nE.eval env aenv)).eval env aenv = nE.eval env aenv := rfl
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  have hm1 := xMask_cost aenv env (f + 7) (.lit (nE.eval env aenv)) (sE.eval env aenv)
  have hm2 := xMask_cost aenv env (f + 6) (.lit (nE.eval env aenv)) (sE.eval env aenv)
  have hz := mcz_cost aenv env f (.lit (nE.eval env aenv)) (.lit (ancE.eval env aenv))
    (by rw [hlit]; exact hn)
  rw [hlit] at hm1 hm2 hz
  rw [cost_seq hm1 (cost_seq hz hm2)]
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
  exact ⟨by omega, by omega, by omega, trivial, trivial⟩

/-- **THE DIFFUSION'S COST**: four uniform bands and one `mcz`. -/
theorem groverDiffusion_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (hn : 2 ≤ (GExpr.var "n").eval env aenv) :
    (elabAt groverGenv aenv (f + 12) env FormalRV.QParamSpec.Programs.groverDiffusion).costN? 0 env aenv
      = some { t := 14 * ((GExpr.var "n").eval env aenv - 2),
               toff := 2 * ((GExpr.var "n").eval env aenv - 2),
               cliff := 4 * (GExpr.var "n").eval env aenv + 3 } := by
  show (elabAt groverGenv aenv (f + 11 + 1) env
    (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  rw [cost_seq (hBand_cost aenv env (f + 9) (.var "n"))
      (cost_seq (xBand_cost aenv env (f + 8) (.var "n"))
        (cost_seq (mcz_cost aenv env f (.var "n") (.var "anc") hn)
          (cost_seq (xBand_cost aenv env (f + 6) (.var "n"))
            (hBand_cost aenv env (f + 6) (.var "n")))))]
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
  exact ⟨by omega, by omega, by omega, trivial, trivial⟩

/-! #### §13.7 The environment is irrelevant on a ground elaborate, and the assembly -/

/-- **THE COST WALK DOES NOT READ THE ENVIRONMENT ON A GROUND ELABORATE.**

    Needed because the `k`-loop elaborates its body under `("t", j) :: env` while the cost walk
    runs at the OUTER `env` — the same two-environment split the `W` column hit at `toBaseCom`.
    It is not a workaround: it says the RESOURCE reading of an ELABORATED program is a property of
    the term alone, which is exactly why `R` can be an independent column. -/
theorem costN_env_irrel (aenv : ArrEnv) (env env' : VarEnv) : ∀ (c : Circ),
    FormalRV.QParam.isGround c = true → ∀ n, c.costN? n env aenv = c.costN? n env' aenv := by
  intro c
  induction c generalizing env env' with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | prim _ _ => intro _ _; rfl
  | Rz q k =>
      intro h n
      have hk : FormalRV.QParam.isLitE k = true := by
        simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h; exact h.2
      cases k <;> simp [FormalRV.QParam.isLitE] at hk
      rfl
  | call _ _ _ | ite _ _ _ _ _ | forRange _ _ _ _ _ | forRangeH _ _ _ _ _
  | forRangeDown _ _ _ _ => intro h; simp [FormalRV.QParam.isGround] at h
  -- a ground record parity charges its ground body once, under the binder
  | cifPar v _ _ _ b ih =>
      intro h n
      have hb := (FormalRV.QParam.isGround_cifPar_parts h).2.2.2.2
      have hk : ∀ k : Nat, b.costN? n ((v, (GExpr.lit 0).eval env aenv + k) :: env) aenv
          = b.costN? n ((v, (GExpr.lit 0).eval env' aenv + k) :: env') aenv :=
        fun _ ↦ ih _ _ hb n
      simp only [Circ.costN?, hk]
  | cif c b ih =>
      intro h n
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      show (if n == 0 then b.costN? 0 env aenv else none)
        = (if n == 0 then b.costN? 0 env' aenv else none)
      rw [ih env env' h.2 0]
  | ctrl q b ih =>
      intro h n
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      exact ih env env' h.2 (n + 1)
  | embed o b ih =>
      intro h n
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      exact ih env env' h.2 n
  | seq a b iha ihb =>
      intro h n
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      show (match a.costN? n env aenv, b.costN? n env aenv with
              | some x, some y => some (x + y) | _, _ => none)
        = (match a.costN? n env' aenv, b.costN? n env' aenv with
              | some x, some y => some (x + y) | _, _ => none)
      rw [iha env env' h.1 n, ihb env env' h.2 n]

/-- **ONE GROVER ITERATION** — oracle then diffusion.  TWO ENVIRONMENTS: the body is
    elaborated under the loop's binder, the cost read at the outer environment. -/
theorem iter_cost (aenv : ArrEnv) (envE envC : VarEnv) (f : Nat)
    (hn : 2 ≤ (GExpr.var "n").eval envE aenv) :
    (elabAt groverGenv aenv (f + 14) envE
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)).costN? 0 envC aenv
      = some { t := 28 * ((GExpr.var "n").eval envE aenv - 2),
               toff := 4 * ((GExpr.var "n").eval envE aenv - 2),
               cliff := 4 * (GExpr.var "n").eval envE aenv
                 + 2 * zeroBits ((GExpr.var "s").eval envE aenv)
                     ((GExpr.var "n").eval envE aenv) + 6 } := by
  have hground : FormalRV.QParam.isGround (elabAt groverGenv aenv (f + 13 + 1) envE
      (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
        ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)) = true := by
    rw [FormalRV.QParam.elab_seq]
    simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
    exact ⟨groverOracle_elab_isGround aenv envE (f + 1) _ _ _,
      groverDiffusion_elab_isGround aenv envE f⟩
  rw [costN_env_irrel aenv envC envE _ hground 0]
  show (elabAt groverGenv aenv (f + 13 + 1) envE _).costN? 0 envE aenv = _
  rw [FormalRV.QParam.elab_seq,
    cost_seq (groverOracle_cost aenv envE (f + 1) (.var "n") (.var "s") (.var "anc") hn)
      (groverDiffusion_cost aenv envE (f + 1) hn)]
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
  exact ⟨by omega, by omega, by omega, trivial, trivial⟩

/-- **THE `k`-LOOP** — `k` identical iterations.  At `k = 0` this is `some {}`: the closed
    form's `28k(n−2)` is `0`, so the ZERO-TRIP case is covered by the same expression rather than
    excluded by a side condition. -/
theorem kLoop_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (hn : 2 ≤ (GExpr.var "n").eval env aenv) :
    (elabAt groverGenv aenv (f + 15) env
        (Circ.forRange "t" (.lit 0) (.var "k")
          (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
            ⨾ FormalRV.QParamSpec.Programs.groverDiffusion))).costN? 0 env aenv
      = some { t := (GExpr.var "k").eval env aenv * (28 * ((GExpr.var "n").eval env aenv - 2)),
               toff := (GExpr.var "k").eval env aenv * (4 * ((GExpr.var "n").eval env aenv - 2)),
               cliff := (GExpr.var "k").eval env aenv
                 * (4 * (GExpr.var "n").eval env aenv
                     + 2 * zeroBits ((GExpr.var "s").eval env aenv)
                         ((GExpr.var "n").eval env aenv) + 6) } := by
  rw [FormalRV.QParam.elab_forRange,
    cost_unrollAsc_const env aenv 0
      ({ t := 28 * ((GExpr.var "n").eval env aenv - 2),
         toff := 4 * ((GExpr.var "n").eval env aenv - 2),
         cliff := 4 * (GExpr.var "n").eval env aenv
           + 2 * zeroBits ((GExpr.var "s").eval env aenv) ((GExpr.var "n").eval env aenv)
           + 6 } : Cost)
      (g := fun j => elabAt groverGenv aenv (f + 14)
        (("t", (GExpr.lit 0).eval env aenv + j) :: env)
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion))
      (fun j => iter_cost aenv (("t", (GExpr.lit 0).eval env aenv + j) :: env) env f hn)]
  simp [nexpr_eval]

/-- **THE RECORD BAND** — `n` measurements and `n` Clifford (each cell is `measure ⨾ cif (X)`,
    and classical feedback does not raise the gate class).

    **THE CLIFFORD FIGURE FELL FROM `2n` TO `n`, AND THAT IS THE CELL, NOT A RELAXED CLAIM.**
    `Circ.mzRecord q r` was `measure q q ⨾ cif q (CX q r ⨾ X q)` — TWO Cliffords per released qubit,
    the `CX` copying the outcome onto a durable wire.  `Circ.mzInto q r` is
    `measure q r ⨾ cif r (X q)`: the measurement writes `r` itself, so only the reset remains. -/
theorem recordBand_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE recE : GExpr) :
    (elabAt groverGenv aenv (f + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (.var "i") (recE.add (.var "i"))))).costN? 0 env aenv
      = some { cliff := nE.eval env aenv, meas := nE.eval env aenv } := by
  rw [FormalRV.QParam.elab_forRange,
    cost_unrollAsc_const env aenv 0 ({ cliff := 1, meas := 1 } : Cost)
      (g := fun k => elabAt groverGenv aenv (f + 4)
        (("i", (GExpr.lit 0).eval env aenv + k) :: env)
        (Circ.mzInto (.var "i") (recE.add (.var "i"))))
      (fun k => rfl)]
  simp [nexpr_eval]

/-- **THE WHOLE PROGRAM'S COST, AT ABSTRACT `n`, `k` AND `s`** — the opening `H`-layer, the
    `k`-loop, the record band. -/
theorem groverProg_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (hn : 2 ≤ (GExpr.var "n").eval env aenv) :
    (elabAt groverGenv aenv (f + 17) env groverProg).costN? 0 env aenv
      = some { t := 28 * (GExpr.var "k").eval env aenv * ((GExpr.var "n").eval env aenv - 2),
               toff := 4 * (GExpr.var "k").eval env aenv * ((GExpr.var "n").eval env aenv - 2),
               cliff := 2 * (GExpr.var "n").eval env aenv
                 + (GExpr.var "k").eval env aenv
                     * (4 * (GExpr.var "n").eval env aenv
                         + 2 * zeroBits ((GExpr.var "s").eval env aenv)
                             ((GExpr.var "n").eval env aenv) + 6),
               meas := (GExpr.var "n").eval env aenv } := by
  show (elabAt groverGenv aenv (f + 15 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "t" (.lit 0) (.var "k")
          (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
            ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)
      ⨾ Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i")
            (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    cost_seq (hBand_cost aenv env (f + 14) (.var "n"))
      (cost_seq (kLoop_cost aenv env f hn)
        (recordBand_cost aenv env (f + 10) (.var "n") ((GExpr.var "rec").add (.var "n"))))]
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
  refine ⟨by ring, by ring, by ring, ?_, ?_⟩ <;> first | trivial | omega

/-- **`grover_R_count` — DISCHARGED.**  The shipped concrete cost walk on the elaborate
    equals `groverCost n k s` at EVERY parameter point with `n ≥ 2`, for every `k` (including
    `k = 0`), every marked string `s`, and every ancilla / record base.

    This is the `R` line the norm asks for and NOT `grover_R_count_symbolic`, which is about the
    SYMBOLIC object and which no amount of work here makes true.  It is nonetheless TRUE and
    PROVED — `FormalRV.Examples.Grover.SClose.grover_R_holds` — so the two walks agree at every parameter point.
    (This docstring used to call the symbolic line FALSE; that was stale.) -/
theorem grover_R_count_holds : grover_R_count := by
  intro n k s anc rec hn
  show (elabAt groverGenv [] (15 + 17) (groverEnv n k s anc rec) groverProg).costN? 0
    (groverEnv n k s anc rec) [] = some (groverCost n k s)
  rw [groverProg_cost [] (groverEnv n k s anc rec) 15 (by exact hn)]
  rfl


#verify_clean FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
#verify_clean FormalRV.Examples.Grover.Spec.andChain_elab_cRev
#verify_clean FormalRV.Examples.Grover.Spec.mcz_cost
#verify_clean FormalRV.Examples.Grover.Spec.hBand_cost
#verify_clean FormalRV.Examples.Grover.Spec.xBand_cost
#verify_clean FormalRV.Examples.Grover.Spec.cost_unrollAsc_maskIf
#verify_clean FormalRV.Examples.Grover.Spec.xMask_cost
#verify_clean FormalRV.Examples.Grover.Spec.groverOracle_cost
#verify_clean FormalRV.Examples.Grover.Spec.groverDiffusion_cost
#verify_clean FormalRV.Examples.Grover.Spec.costN_env_irrel
#verify_clean FormalRV.Examples.Grover.Spec.iter_cost
#verify_clean FormalRV.Examples.Grover.Spec.kLoop_cost
#verify_clean FormalRV.Examples.Grover.Spec.recordBand_cost
#verify_clean FormalRV.Examples.Grover.Spec.groverProg_cost
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_count_holds

end FormalRV.Examples.Grover.Spec
