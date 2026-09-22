/-
  FormalRV.Examples.Primer.Resource — ★★★★★
  **THE RESOURCE COLUMN FOR `FormalRV/Examples/Primer/01_primer.prog`.**

  ★ SIX PIECES PER ROW, and all six or the row does not count:
      `_resource_is_the_parse`  the parsed block, pinned by `rfl` (anti-drift).  ⚠ every one of
                                these was READ off `#eval repr <row>.resource`, not guessed.
      `_resource_is_not_empty`  ⚠⚠ `specCostOK` is `∀ (k,v) ∈ b.resource, …`, so an EMPTY list
                                holds of EVERY cost — without this the column is green and dead
      `_cost`                   `Circ.cost?` of the elaborated call
      `_specCostOK`             the parsed block met by the priced cost
      `_refutes_a_wrong_*`      ⚠⚠ THE NEGATIVE CONTROL, at an ARBITRARY `Cost`, plus an
                                INHABITED instance at concrete parameters
      `#print axioms`           exactly `propext`, `Classical.choice`, `Quot.sound`

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS — toffoli / t / clifford / rot / meas.  `ops`, `qubits`,
  `depth`, `width` and `toffdepth` dispatch to `True`.  The `trivial`s below are one per line so
  that stays visible: those keys are DECORATION, not claims.

  ⚠⚠⚠ **TWELVE OF TWELVE ROWS ARE PROVED — `rungCell` CLOSED 2026-08-25, §9.**

  ⚠⚠ **AND THE VERDICT THIS HEADER USED TO CARRY IS RETRACTED.**  It said *"ELEVEN OF TWELVE ROWS
  ARE PROVED.  `rungCell` IS REFUTED — §7"* (a §-pointer that was itself wrong; the row is §9) and
  *"AND THE `.prog` IS NOT THE SUSPECT"*, on the ground that the declared `rot: 3` recorded the
  true EMISSION — `rzCtrlCost`'s census, THREE `app1`s — while `crzCost`'s `2` was the filed
  defect `crzCost-undercounts-by-one-rotation`.  **THAT DEFENCE IS FALSE AT `k = 0`, WHICH THE OLD
  SECTION NEVER MEASURED.**  The three ABC rotations carry the HALVED angle, index `k + 2`, and
  `rzCost` classifies by index: at `k = 0` they are three `T`s, so even the three-rotation model
  says `t = 3, rot = 0`.  The old line declared `t: 3` AND `rot: 3` at that same point — SIX
  rotation-class leaves out of a five-leaf term with THREE.  It was not "the emission"; it was the
  emission's `k ≥ 1` arm with an unconditional `rot` that double-counts `k = 0`.

  ★ The `.prog` line is now `t: (if k = 0 then 2 else 0)`, `rot: (if k = 0 then 0 else 2)`,
  `clifford: 2` — `Circ.cost?`'s value at every `k`, measured at `k ∈ {0,1,2,3,5,7}`.
  **`crzCost` AND `rzCost` DID NOT MOVE**, and the `crzCost`-vs-`rzCtrlCost` disagreement is still
  filed and still shipped as arithmetic (§9c).

  ⚠ `rzLadder` IS STATED AT `j = jm + 3`, WHICH IS ITS OWN `requires 3 ≤ j`, AND THAT IS
  LOAD-BEARING, not cosmetic: `rzCost` classifies an `Rz` BY INDEX, so at `j ∈ {0,1}` the cell is
  a Clifford and at `j = 2` it is a `T`.  §5c measures all three and shows the declared
  `clifford: 0, rot: n` is FALSE off the `requires`.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.  After editing
  `01_primer.prog`, touch THIS file or the `rfl` parse pins silently keep the OLD parse.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.ExprLemmas
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.Examples.Primer.Resource

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (popcN popcN_succ sum_bitmask cost_seq cost_add_eq cost_unrollAsc_const cost_call_forRange_sum cost_call_forRange_const)

set_option maxHeartbeats 1600000

/-! ## §0 THE FILE, AS A PARSE -/

prog_env pG from "FormalRV/Examples/Primer/01_primer.prog"
qparmspec_defs pGD from "FormalRV/Examples/Primer/01_primer.prog"

/-- ⚠ ANTI-DRIFT: `01_primer.prog` is a LIBRARY with no `use` header, so its twelve gadgets are
    the whole environment.  A gadget added or removed breaks the build here. -/
theorem pG_count : pG.length = 12 := rfl

theorem pG_names :
    pG.map GadgetDef.name
      = ["probe", "kickbackCX", "qubitSwap", "nparH", "hLayerCollapsed", "rzLadder", "rungCell",
         "MAJ", "deferMz", "mz", "gadgetPaper", "djOracle"] := rfl

/-! ## §0a ★★★★ THE `popCountBelow` BRIDGE — the `.prog`'s own `define`, EVALUATED

⚠ `01_primer.prog` declares `define popCountBelow(n, a) = Σ i < n . bit(a, i)` and
`define bit(e, k) = (e >> k) % 2`, so `djOracle`'s `clifford` line parses to
`SExpr.app "popCountBelow" […]` and reaching a number means unfolding TWO nested defines.
★ Nothing new is proved here: the `Σ` walk is `QParamEval.evalF_sum_nat`, the summand is
`QParamEval.evalF_bit_any`, and the `.app` step is `QParamEval.evalF_app_any`. -/

/-- `popcN` (the rail's ℕ popcount) as a `List` sum — the shape `evalF_sum_nat` hands back.
    ⚠ An arithmetic identity, NOT a loop rule. -/
theorem popcN_eq_list_sum (C : Nat) : ∀ n : Nat,
    popcN C n = ((List.range n).map (fun j => if C.testBit j then 1 else 0)).sum := by
  intro n
  induction n with
  | zero => simp [popcN]
  | succ t ih => rw [popcN_succ, ih, List.range_succ]; simp

/-- ★★★★★ **`popCountBelow(A, B)` IS `popcN`.**  Stated at ABSTRACT argument expressions, so the
    three `djOracle` keys that mention it are all instances.
    ⚠ Fuel `F + 2`: one `.app` for `popCountBelow`, one for the `bit` it calls. -/
theorem popCountBelow_app_eval_gen (de : DefEnv)
    (hlkP : de.find? (fun q => q.1 == "popCountBelow")
      = some ("popCountBelow", { params := ["n","a"],
                                 body := SExpr.sum "i" (SExpr.var "n")
                                   (SExpr.app "bit" [SExpr.var "a", SExpr.var "i"]) }))
    (hlkB : de.find? (fun q => q.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (A B : SExpr) (nv xv : Nat)
    (hA : SExpr.evalF de (F + 1) c A = ((nv : ℕ) : ℂ))
    (hB : SExpr.evalF de (F + 1) c B = ((xv : ℕ) : ℂ)) :
    SExpr.evalF de (F + 2) c (SExpr.app "popCountBelow" [A, B])
      = ((popcN xv nv : ℕ) : ℂ) := by
  rw [evalF_app_any de (F + 1) c "popCountBelow" "popCountBelow" [A, B] _ hlkP]
  rw [evalF_sum_nat de (F + 1) _ "i" (SExpr.var "n")
        (SExpr.app "bit" [SExpr.var "a", SExpr.var "i"]) nv
        (fun j => if xv.testBit j then 1 else 0)
        (by rw [evalF_var_any]
            show toN (SExpr.evalF de (F + 1) c A) = nv
            rw [hA]; exact toN_natCast nv)
        (by intro j _
            rw [evalF_app_any de F _ "bit" "bit" [SExpr.var "a", SExpr.var "i"] _ hlkB]
            -- ⚠ `SExpr.evalF` is a WF recursion, so the callee `Ctx` is NOT defeq-transparent
            --   until the two argument evaluations are rewritten by their own arm.
            simp only [List.map_cons, List.map_nil, evalF_var_any]
            refine evalF_bit_any de F _ "e" "k" xv j ?_ ?_
            · show SExpr.evalF de (F + 1) c B = ((xv : ℕ) : ℂ)
              exact hB
            · rfl)]
  rw [popcN_eq_list_sum]

/-- the `pGD` instance — this file's own `djOracle` column reads unchanged. -/
theorem popCountBelow_app_eval (F : Nat) (c : Ctx) (A B : SExpr) (nv xv : Nat)
    (hA : SExpr.evalF pGD (F + 1) c A = ((nv : ℕ) : ℂ))
    (hB : SExpr.evalF pGD (F + 1) c B = ((xv : ℕ) : ℂ)) :
    SExpr.evalF pGD (F + 2) c (SExpr.app "popCountBelow" [A, B])
      = ((popcN xv nv : ℕ) : ℂ) :=
  popCountBelow_app_eval_gen pGD rfl rfl F c A B nv xv hA hB

/-- the `if l = r then a else b` arm at ANY fuel — `.iteCmp` does not consume fuel
    (`QParamExpr.lean:438`), so `evalF_iteCmp'`'s `64` was never load-bearing. -/
theorem evalF_iteCmp_any (de : DefEnv) (f : Nat) (c : Ctx) (op : CmpOp) (l r a b : SExpr) :
    SExpr.evalF de f c (.iteCmp op l r a b)
      = (if cmpHolds op (SExpr.evalF de f c l) (SExpr.evalF de f c r)
         then SExpr.evalF de f c a else SExpr.evalF de f c b) := by
  simp [SExpr.evalF]


/-! ## §1 `probe` — the leaf with NO parameters

★ A LEAF's cost is `rfl`: the body is one `CX`, so `elabAt` yields a closed term and `Circ.cost?`
folds it to a numeral at ANY fuel `F + 2`.  ⚠ THE FUEL IS `F + 2`, NOT THE NUMERAL `2` — a caller
puts this callee at whatever fuel it had minus one, and a numeral pin cannot be composed. -/

qparmspec_def probeR from
  "FormalRV/Examples/Primer/01_primer.prog" for "probe"

theorem probe_resource_is_the_parse :
    probeR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 1), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 1),
         (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 1),
         (ResKey.qubits, SExpr.lit 2)] := rfl

/-- ⚠⚠ `specCostOK` is `∀ (k,v) ∈ resource, …`; an EMPTY list holds of EVERY cost. -/
theorem probe_resource_is_not_empty : probeR.resource ≠ [] := by
  rw [probe_resource_is_the_parse]; simp

theorem probe_cost (F : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 2) env
        (Circ.call "probe" [] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := rfl

theorem probe_specCostOK (F : Nat) (c : Ctx) :
    specCostOK probeR pGD F c { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [probe_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth`  is NOT a `specCostOK` key
  · trivial   -- ⚠ `width`  is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem probe_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 1) :
    ¬ specCostOK probeR pGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 1) ∈ probeR.resource := by
    rw [probe_resource_is_the_parse]; simp
  -- ⚠ the type ascription is what REDUCES `specCostOK`'s `match` on the literal key.
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.lit 1)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND THE CONTROL IS INHABITED. -/
theorem probe_refutes_two (F : Nat) (c : Ctx) :
    ¬ specCostOK probeR pGD F c { cliff := 2 } :=
  probe_refutes_a_wrong_clifford F c { cliff := 2 } (by decide)


/-! ## §2 `kickbackCX` — the leaf, PARAMETRIC in both wires

⚠ `ctl` and `tgt` are universally quantified in the cost statement: they are WIRE INDICES and the
cost walk never reads them.  That is the whole content of "a CNOT costs one Clifford wherever it
sits". -/

qparmspec_def kickbackCXR from
  "FormalRV/Examples/Primer/01_primer.prog" for "kickbackCX"

theorem kickbackCX_resource_is_the_parse :
    kickbackCXR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 1), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 1),
         (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 1)] := rfl

theorem kickbackCX_resource_is_not_empty : kickbackCXR.resource ≠ [] := by
  rw [kickbackCX_resource_is_the_parse]; simp

theorem kickbackCX_cost (F ctl tgt : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 2) env
        (Circ.call "kickbackCX" [GExpr.lit ctl, GExpr.lit tgt] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := rfl

theorem kickbackCX_specCostOK (F : Nat) (c : Ctx) :
    specCostOK kickbackCXR pGD F c { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [kickbackCX_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops`   is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem kickbackCX_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 1) :
    ¬ specCostOK kickbackCXR pGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 1) ∈ kickbackCXR.resource := by
    rw [kickbackCX_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.lit 1)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED — a kickback is ONE Clifford, not the two a `CX`-plus-phase reading would give. -/
theorem kickbackCX_refutes_two (F : Nat) (c : Ctx) :
    ¬ specCostOK kickbackCXR pGD F c { cliff := 2 } :=
  kickbackCX_refutes_a_wrong_clifford F c { cliff := 2 } (by decide)


/-! ## §3 `qubitSwap` — three `CX`s -/

qparmspec_def qubitSwapR from
  "FormalRV/Examples/Primer/01_primer.prog" for "qubitSwap"

theorem qubitSwap_resource_is_the_parse :
    qubitSwapR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 3), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 3),
         (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 3)] := rfl

theorem qubitSwap_resource_is_not_empty : qubitSwapR.resource ≠ [] := by
  rw [qubitSwap_resource_is_the_parse]; simp

theorem qubitSwap_cost (F a b : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 4) env
        (Circ.call "qubitSwap" [GExpr.lit a, GExpr.lit b] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 3, rot := 0, meas := 0 } := rfl

theorem qubitSwap_specCostOK (F : Nat) (c : Ctx) :
    specCostOK qubitSwapR pGD F c { t := 0, toff := 0, cliff := 3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [qubitSwap_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem qubitSwap_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 3) :
    ¬ specCostOK qubitSwapR pGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 3) ∈ qubitSwapR.resource := by
    rw [qubitSwap_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.lit 3)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED — a SWAP is three `CX`s, not one. -/
theorem qubitSwap_refutes_one (F : Nat) (c : Ctx) :
    ¬ specCostOK qubitSwapR pGD F c { cliff := 1 } :=
  qubitSwap_refutes_a_wrong_clifford F c { cliff := 1 } (by decide)


/-! ## §4 `deferMz` — two `CX`s -/

qparmspec_def deferMzR from
  "FormalRV/Examples/Primer/01_primer.prog" for "deferMz"

theorem deferMz_resource_is_the_parse :
    deferMzR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 2),
         (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 2)] := rfl

theorem deferMz_resource_is_not_empty : deferMzR.resource ≠ [] := by
  rw [deferMz_resource_is_the_parse]; simp

/-- ⚠⚠ THE `meas` KEY IS `0`, AND THAT IS THE POINT OF THE GADGET.  `deferMz` is the DEFERRED
    measurement: the `.prog` writes the swap-out coherently, so `Circ.cost?` sees NO `.measure`
    node.  Contrast §6's `mz`, whose `meas` really is `1`. -/
theorem deferMz_cost (F a w : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 3) env
        (Circ.call "deferMz" [GExpr.lit a, GExpr.lit w] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 2, rot := 0, meas := 0 } := rfl

theorem deferMz_specCostOK (F : Nat) (c : Ctx) :
    specCostOK deferMzR pGD F c { t := 0, toff := 0, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [deferMz_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem deferMz_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK deferMzR pGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ deferMzR.resource := by
    rw [deferMz_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠⚠ AND A SECOND NEGATIVE CONTROL ON THE KEY THAT MATTERS: the block ALSO refuses a cost that
    charges a measurement.  Without this the `meas: 0` line would be decoration. -/
theorem deferMz_refutes_a_wrong_meas (F : Nat) (c : Ctx) (k : Cost) (hk : k.meas ≠ 0) :
    ¬ specCostOK deferMzR pGD F c k := by
  intro h
  have hmem : (ResKey.meas, SExpr.lit 0) ∈ deferMzR.resource := by
    rw [deferMz_resource_is_the_parse]; simp
  have h2 : ((k.meas : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.lit 0)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED, on BOTH controls. -/
theorem deferMz_refutes_three (F : Nat) (c : Ctx) :
    ¬ specCostOK deferMzR pGD F c { cliff := 3 } :=
  deferMz_refutes_a_wrong_clifford F c { cliff := 3 } (by decide)

theorem deferMz_refutes_a_measured_cost (F : Nat) (c : Ctx) :
    ¬ specCostOK deferMzR pGD F c { cliff := 2, meas := 1 } :=
  deferMz_refutes_a_wrong_meas F c { cliff := 2, meas := 1 } (by decide)


/-! ## §5 `MAJ` — the Toffoli row

★ THE ONLY ROW IN THIS FILE WITH A NONZERO `toffoli`/`t`, so it is the only one whose negative
control can be about a MAGIC key rather than a Clifford one.  ⚠ `Circ.CCX`'s cost is
`xCtrlCost 2 = blocksCost (ctrlBlocks 0 (0,1))`, DEFEQ to `{t := 7, toff := 1}` but not
syntactically it — which is why the `_cost` pin below is a bare `rfl` (full defeq) and not a
`refine`d `cost_seq` chain (where the unreduced projection would reach an `omega` that cannot
unfold it). -/

qparmspec_def MAJR from
  "FormalRV/Examples/Primer/01_primer.prog" for "MAJ"

theorem MAJ_resource_is_the_parse :
    MAJR.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 3),
         (ResKey.toffdepth, SExpr.lit 1),
         (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 3)] := rfl

theorem MAJ_resource_is_not_empty : MAJR.resource ≠ [] := by
  rw [MAJ_resource_is_the_parse]; simp

theorem MAJ_cost (F a b cin : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 4) env
        (Circ.call "MAJ" [GExpr.lit a, GExpr.lit b, GExpr.lit cin] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem MAJ_specCostOK (F : Nat) (c : Ctx) :
    specCostOK MAJR pGD F c { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [MAJ_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth`     is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width`     is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops`       is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`, on the `t` key — the one a Toffoli row exists
    to pin. -/
theorem MAJ_refutes_a_wrong_t (F : Nat) (c : Ctx) (k : Cost) (hk : k.t ≠ 7) :
    ¬ specCostOK MAJR pGD F c k := by
  intro h
  have hmem : (ResKey.t, SExpr.lit 7) ∈ MAJR.resource := by
    rw [MAJ_resource_is_the_parse]; simp
  have h2 : ((k.t : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.lit 7)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)] at h2
  exact hk (by exact_mod_cast h2)

theorem MAJ_refutes_a_wrong_toffoli (F : Nat) (c : Ctx) (k : Cost) (hk : k.toff ≠ 1) :
    ¬ specCostOK MAJR pGD F c k := by
  intro h
  have hmem : (ResKey.toffoli, SExpr.lit 1) ∈ MAJR.resource := by
    rw [MAJ_resource_is_the_parse]; simp
  have h2 : ((k.toff : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.lit 1)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED — `{t := 4}` is the count a "T-count 4 Toffoli" (measurement-assisted) reading
    would give, and this block REFUSES it. -/
theorem MAJ_refutes_t_four (F : Nat) (c : Ctx) :
    ¬ specCostOK MAJR pGD F c { t := 4, toff := 1, cliff := 2 } :=
  MAJ_refutes_a_wrong_t F c { t := 4, toff := 1, cliff := 2 } (by decide)

theorem MAJ_refutes_toffoli_zero (F : Nat) (c : Ctx) :
    ¬ specCostOK MAJR pGD F c { t := 7, toff := 0, cliff := 2 } :=
  MAJ_refutes_a_wrong_toffoli F c { t := 7, toff := 0, cliff := 2 } (by decide)


/-! ## §6 `mz` — the MEASURING row

★★ THE `meas` KEY IS REAL HERE.  The body is `measure q0 ↦ c[cb]` then `when c[cb]: X(q0)`, and
`Circ.costN?`'s `.cif` arm at `n = 0` prices the BODY UNCONDITIONALLY (`GateLang.lean:2017`) — so
the `X` is charged whether or not the branch is taken.  ⚠⚠ THAT IS A WORST-CASE READING, and it is
the reading `specCostOK` is an equality against; a `resource` line is a BOUND, not an expectation.
The declared `clifford: 1` matches it exactly. -/

qparmspec_def mzR from
  "FormalRV/Examples/Primer/01_primer.prog" for "mz"

theorem mz_resource_is_the_parse :
    mzR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 1), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 1), (ResKey.depth, SExpr.lit 2),
         (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 2),
         (ResKey.qubits, SExpr.lit 1)] := rfl

theorem mz_resource_is_not_empty : mzR.resource ≠ [] := by
  rw [mz_resource_is_the_parse]; simp

theorem mz_cost (F q0 cb : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 4) env
        (Circ.call "mz" [GExpr.lit q0, GExpr.lit cb] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 1 } := rfl

theorem mz_specCostOK (F : Nat) (c : Ctx) :
    specCostOK mzR pGD F c { t := 0, toff := 0, cliff := 1, rot := 0, meas := 1 } := by
  intro key val hmem
  rw [mz_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · trivial
  · trivial
  · trivial
  · trivial

/-- ⚠⚠ NEGATIVE CONTROL ON THE `meas` KEY, at an ARBITRARY `Cost` — the one key that separates
    `mz` from `deferMz`. -/
theorem mz_refutes_a_wrong_meas (F : Nat) (c : Ctx) (k : Cost) (hk : k.meas ≠ 1) :
    ¬ specCostOK mzR pGD F c k := by
  intro h
  have hmem : (ResKey.meas, SExpr.lit 1) ∈ mzR.resource := by
    rw [mz_resource_is_the_parse]; simp
  have h2 : ((k.meas : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.lit 1)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)] at h2
  exact hk (by exact_mod_cast h2)

theorem mz_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 1) :
    ¬ specCostOK mzR pGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 1) ∈ mzR.resource := by
    rw [mz_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.lit 1)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED — `deferMz`'s OWN cost (two Cliffords, no measurement) is REFUSED by `mz`'s
    block.  The two rows are genuinely different claims. -/
theorem mz_refutes_the_deferMz_cost (F : Nat) (c : Ctx) :
    ¬ specCostOK mzR pGD F c { t := 0, toff := 0, cliff := 2, rot := 0, meas := 0 } :=
  mz_refutes_a_wrong_meas F c _ (by decide)


open FormalRV.QParamSpec.BasisCostAlgebra (cost_unrollAsc_sum)
open FormalRV.QParamSpec.BasisRail (valN_add valN_mul valN_lit valN_var valN_iteCmp_eq)

/-! ## §7 THE FOUR LOOP ROWS — `nparH`, `hLayerCollapsed`, `rzLadder`, `djOracle`

★ All four are one `for` over one leaf, so all four are `cost_unrollAsc_const` or
`cost_unrollAsc_sum` and NOT four inductions.  What differs is only the leaf:

  * `nparH` puts its `H` at `base + i` and `hLayerCollapsed` puts it at `base` — SAME COST, and
    that is exactly the point the two rungs make together: a cost walk never reads a wire index.
  * `rzLadder`'s leaf is an `Rz` at index `j`, which is a rotation **only for `j ≥ 3`** — the row's
    own `requires 3 ≤ j`.  At `j ≤ 2` the same circuit is Clifford (`j = 0, 1`) or a `T` (`j = 2`),
    so the declared `rot: n` would be FALSE there.  The hypothesis is written as `j = J + 3`.
  * `djOracle`'s leaf is a bitmask `ite`, so its total is `popc`, not the width. -/

/-! ### §7a `nparH` -/

qparmspec_def nparHR from
  "FormalRV/Examples/Primer/01_primer.prog" for "nparH"

theorem nparH_resource_is_the_parse :
    nparHR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.var "n"), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 1),
         (ResKey.width, SExpr.var "n"), (ResKey.ops, SExpr.var "n"),
         (ResKey.qubits, SExpr.var "n")] := rfl

theorem nparH_resource_is_not_empty : nparHR.resource ≠ [] := by
  rw [nparH_resource_is_the_parse]; simp

theorem nparH_cost (F N B : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 3) env
        (Circ.call "nparH" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt pG [] (F+1) (("i", 0+k) :: env)
            (Circ.H (GExpr.add (GExpr.lit B) (GExpr.var "i")))) (N - 0)).costN? 0 env [] = _
  rw [cost_unrollAsc_const env [] 0 ({ cliff := 1 } : Cost) (fun _ => rfl) (N - 0)]
  simp

theorem nparH_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK nparHR pGD F c { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [nparH_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial

theorem nparH_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ N) :
    ¬ specCostOK nparHR pGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.var "n") ∈ nparHR.resource := by
    rw [nparH_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.var "n")) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)] at h2
  exact hk (by exact_mod_cast h2)

theorem nparH_refutes_one_at_four (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((4 : ℕ) : ℂ)) :
    ¬ specCostOK nparHR pGD F c { cliff := 1 } :=
  nparH_refutes_a_wrong_clifford F c 4 hn { cliff := 1 } (by decide)

/-! ### §7b `hLayerCollapsed` — the SAME cost at a COLLAPSED wire

⚠⚠ The leaf is `H(base)` — the loop index is NOT in the wire, so all `n` gates hit the same qubit.
The cost is still `n`, and `nparH_cost`/`hLayerCollapsed_cost` differing in nothing but the leaf's
wire expression is the proof that the walk does not read it. -/

qparmspec_def hLayerR from
  "FormalRV/Examples/Primer/01_primer.prog" for "hLayerCollapsed"

theorem hLayer_resource_is_the_parse :
    hLayerR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.var "n"), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.var "n"),
         (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.var "n"),
         (ResKey.qubits, SExpr.lit 1)] := rfl

theorem hLayer_resource_is_not_empty : hLayerR.resource ≠ [] := by
  rw [hLayer_resource_is_the_parse]; simp

theorem hLayer_cost (F N B : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 3) env
        (Circ.call "hLayerCollapsed" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt pG [] (F+1) (("i", 0+k) :: env)
            (Circ.H (GExpr.lit B))) (N - 0)).costN? 0 env [] = _
  rw [cost_unrollAsc_const env [] 0 ({ cliff := 1 } : Cost) (fun _ => rfl) (N - 0)]
  simp

theorem hLayer_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK hLayerR pGD F c { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [hLayer_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial

theorem hLayer_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ N) :
    ¬ specCostOK hLayerR pGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.var "n") ∈ hLayerR.resource := by
    rw [hLayer_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.var "n")) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)] at h2
  exact hk (by exact_mod_cast h2)

theorem hLayer_refutes_one_at_four (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((4 : ℕ) : ℂ)) :
    ¬ specCostOK hLayerR pGD F c { cliff := 1 } :=
  hLayer_refutes_a_wrong_clifford F c 4 hn { cliff := 1 } (by decide)

/-! ### §7c `rzLadder` — and `3 ≤ j` IS LOAD-BEARING

⚠⚠ `rzCost` prices an `Rz` BY ITS INDEX: `j = 0` is `Z` and `j = 1` is `S` (Clifford), `j = 2` is
`T`, and only `j ≥ 3` is a `rot`.  The row declares `clifford: 0, t: 0, rot: n`, which is true ONLY
on its own `requires 3 ≤ j` — at `j = 2` the same circuit is `t: n`, at `j ≤ 1` it is `clifford: n`.
The cost lemma writes the hypothesis as `j = J + 3` so it cannot be dropped by accident. -/

qparmspec_def rzLadderR from
  "FormalRV/Examples/Primer/01_primer.prog" for "rzLadder"

theorem rzLadder_resource_is_the_parse :
    rzLadderR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 0), (ResKey.rot, SExpr.var "n"),
         (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.var "n"),
         (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.var "n"),
         (ResKey.qubits, SExpr.lit 1)] := rfl

theorem rzLadder_resource_is_not_empty : rzLadderR.resource ≠ [] := by
  rw [rzLadder_resource_is_the_parse]; simp

theorem rzLadder_cost (F N Q J : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 3) env
        (Circ.call "rzLadder" [GExpr.lit N, GExpr.lit Q, GExpr.lit (J+3)] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 0, rot := N, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt pG [] (F+1) (("i", 0+k) :: env)
            (Circ.Rz (GExpr.lit Q) (GExpr.lit (J+3)))) (N - 0)).costN? 0 env [] = _
  rw [cost_unrollAsc_const env [] 0 ({ rot := 1 } : Cost) (fun _ => rfl) (N - 0)]
  simp

/-- ⚠⚠ AND THE HYPOTHESIS IS NOT DECORATION: at `j = 2` the SAME ladder is `t: n`, so the declared
    `rot: n` / `t: 0` is FALSE there.  Measured at `n = 3, j = 2`. -/
theorem rzLadder_at_index_two_is_T (F Q : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 3) env
        (Circ.call "rzLadder" [GExpr.lit 3, GExpr.lit Q, GExpr.lit 2] MapExpr.idM))
      = some { t := 3, toff := 0, cliff := 0, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt pG [] (F+1) (("i", 0+k) :: env)
            (Circ.Rz (GExpr.lit Q) (GExpr.lit 2))) (3 - 0)).costN? 0 env [] = _
  rw [cost_unrollAsc_const env [] 0 ({ t := 1 } : Cost) (fun _ => rfl) (3 - 0)]
  simp

theorem rzLadder_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK rzLadderR pGD F c { t := 0, toff := 0, cliff := 0, rot := N, meas := 0 } := by
  intro key val hmem
  rw [rzLadder_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial

theorem rzLadder_refutes_a_wrong_rot (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.rot ≠ N) :
    ¬ specCostOK rzLadderR pGD F c k := by
  intro h
  have hmem : (ResKey.rot, SExpr.var "n") ∈ rzLadderR.resource := by
    rw [rzLadder_resource_is_the_parse]; simp
  have h2 : ((k.rot : ℕ) : ℤ) = toI (SExpr.evalF pGD F c (SExpr.var "n")) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)] at h2
  exact hk (by exact_mod_cast h2)

theorem rzLadder_refutes_zero_at_three (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK rzLadderR pGD F c { rot := 0 } :=
  rzLadder_refutes_a_wrong_rot F c 3 hn { rot := 0 } (by decide)

/-! ### §7d `djOracle` — the bitmask row the `popCountBelow` bridge was built for -/

qparmspec_def djOracleR from
  "FormalRV/Examples/Primer/01_primer.prog" for "djOracle"

theorem djOracle_resource_is_the_parse :
    djOracleR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.app "popCountBelow" [SExpr.var "n", SExpr.var "a"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.depth, SExpr.app "popCountBelow" [SExpr.var "n", SExpr.var "a"]),
         (ResKey.ops, SExpr.app "popCountBelow" [SExpr.var "n", SExpr.var "a"]),
         (ResKey.qubits,
           SExpr.iteCmp CmpOp.eq (SExpr.app "popCountBelow" [SExpr.var "n", SExpr.var "a"])
             (SExpr.lit 0) (SExpr.lit 0)
             (SExpr.add (SExpr.app "popCountBelow" [SExpr.var "n", SExpr.var "a"])
               (SExpr.lit 1)))] := rfl

theorem djOracle_resource_is_not_empty : djOracleR.resource ≠ [] := by
  rw [djOracle_resource_is_the_parse]; simp

/-- the ONE name `djOracle`'s price depends on — and it is `rfl` in every file that `use`s the
    primer. -/
abbrev djOracleHas (E : GadgetEnv) : Prop :=
  GadgetEnv.find E "djOracle" = GadgetEnv.find pG "djOracle"

theorem pG_has_djOracle : djOracleHas pG := rfl

/-- ★★★★★ **THE ORACLE'S PRICE, AT AN ARBITRARY ENVIRONMENT.**
    ⚠ Fuel `F + 4`, not `F + 3`: the cell is itself an `ite`, and a branch at a symbolic `F` is
    STUCK — the failure reads as a `rfl` mismatch on `Circ.skip`.
    ⚠⚠ AND IT IS STATED AT AN ARBITRARY `G`.  `10_DJ.prog` `use`s this file, so `dj`'s row needs
    this lemma at ITS env, and `rfl` transport does NOT work at a symbolic fuel — `elabAt` matches
    fuel first, so both sides are stuck before `GadgetEnv.find` is consulted.  What transports is
    the LOOKUP, and `djOracle`'s body calls nothing, so ONE name is the whole dependency. -/
theorem djOracle_cost_at (G : GadgetEnv) (hG : djOracleHas G) (F N A : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt G [] (F + 4) env
        (Circ.call "djOracle" [GExpr.lit N, GExpr.lit A] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN A N, rot := 0, meas := 0 } := by
  have hpeel : FormalRV.QParam.elabAt G [] (F + 4) env
      (Circ.call "djOracle" [GExpr.lit N, GExpr.lit A] MapExpr.idM)
      = FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt G [] (F+2) (("i", 0+k) :: env)
            (Circ.ite (GPred.testBit (GExpr.lit A) (GExpr.var "i"))
              (Circ.CX (GExpr.var "i") (GExpr.lit N)) Circ.skip)) (N - 0) := by
    rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := ([] : ArrEnv)) (f := F+3) (env := env)
          (n := "djOracle") (hG.trans rfl) _ rfl]
    rfl
  show (FormalRV.QParam.elabAt G [] (F + 4) env
      (Circ.call "djOracle" [GExpr.lit N, GExpr.lit A] MapExpr.idM)).costN? 0 env [] = _
  rw [hpeel]
  rw [cost_unrollAsc_sum env [] 0
        (fun k => ({ cliff := if Nat.testBit A k then 1 else 0 } : Cost))
        (fun k => by
          rw [FormalRV.QParam.elab_ite]
          cases hb : Nat.testBit A k <;> simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hb] <;> rfl) (N - 0)]
  simp only [Nat.sub_zero, Finset.sum_const_zero]
  rw [sum_bitmask A 1 N]
  simp

/-- the `pG` instance — this file's own column reads unchanged. -/
theorem djOracle_cost (F N A : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 4) env
        (Circ.call "djOracle" [GExpr.lit N, GExpr.lit A] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN A N, rot := 0, meas := 0 } :=
  djOracle_cost_at pG pG_has_djOracle F N A env

theorem djOracle_specCostOK (F : Nat) (c : Ctx) (N A : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ)) :
    specCostOK djOracleR pGD (F + 2) c
      { t := 0, toff := 0, cliff := popcN A N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [djOracle_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN A N)
      (popCountBelow_app_eval F c (SExpr.var "n") (SExpr.var "a") N A
        (by rw [evalF_var_any]; exact hn) (by rw [evalF_var_any]; exact ha))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial

theorem djOracle_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N A : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ popcN A N) :
    ¬ specCostOK djOracleR pGD (F + 2) c k := by
  intro h
  have hcol := djOracle_specCostOK F c N A hn ha
  have hmem : (ResKey.clifford, SExpr.app "popCountBelow" [SExpr.var "n", SExpr.var "a"])
      ∈ djOracleR.resource := by rw [djOracle_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hcol _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-- ⚠⚠ INHABITED, AND OFF THE COINCIDENCE.  The oracle costs the POPCOUNT, not the width: at
    `n = 5, a = 21` it is `3`, and the row REFUSES `5`.  ★ At `a = 2^n − 1` the two agree, which is
    the same trap `93_PauliCond` fell into — stated here so it cannot be rediscovered as a "fix". -/
theorem djOracle_refutes_the_width_at_a_sparse_a (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((5 : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((21 : ℕ) : ℂ)) :
    ¬ specCostOK djOracleR pGD (F + 2) c { cliff := 5 } :=
  djOracle_refutes_a_wrong_clifford F c 5 21 hn ha { cliff := 5 } (by decide)


/-! ## §8 `gadgetPaper` — a MEASUREMENT-CONDITIONED body, priced

★ `Circ.cif` costs its BODY at `n = 0` (`GateLang.lean`'s `costN?`), i.e. the WORST-CASE branch,
which is what a `resource` line means.  The `2*n + 2` is `n` CXs + one `H` + `n` `Rz(·, 0)` — and
`Rz` AT INDEX 0 IS A `Z`, a CLIFFORD, not a rotation — plus the `X` inside the `when`.
⚠ Miss the `X` and the row reads `2*n + 1`; miss that `Rz(·,0)` is Clifford and it reads
`clifford: n + 2, rot: n`.  Both are one-token errors and neither is visible in the source text. -/

qparmspec_def gadgetPaperR from
  "FormalRV/Examples/Primer/01_primer.prog" for "gadgetPaper"

theorem gadgetPaper_resource_is_the_parse :
    gadgetPaperR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 2)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 1),
         (ResKey.ops, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 3))] := rfl

theorem gadgetPaper_resource_is_not_empty : gadgetPaperR.resource ≠ [] := by
  rw [gadgetPaper_resource_is_the_parse]; simp

theorem gadgetPaper_cost (F D A N CB : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 8) env
        (Circ.call "gadgetPaper"
          [GExpr.lit D, GExpr.lit A, GExpr.lit N, GExpr.lit CB] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 2*N + 2, rot := 0, meas := 1 } := by
  have hCX : (FormalRV.QParam.unrollAsc
      (fun k => FormalRV.QParam.elabAt pG [] (F+4) (("i", 0+k) :: env)
        (Circ.CX (GExpr.add (GExpr.lit D) (GExpr.var "i")) (GExpr.lit A))) (N - 0)).costN? 0 env []
      = some ({ cliff := N } : Cost) := by
    rw [cost_unrollAsc_const env [] 0 ({ cliff := 1 } : Cost) (fun _ => rfl) (N - 0)]
    simp
  have hRz : (FormalRV.QParam.unrollAsc
      (fun k => FormalRV.QParam.elabAt pG [] (F+1) (("i", 0+k) :: env)
        (Circ.Rz (GExpr.add (GExpr.lit D) (GExpr.var "i")) (GExpr.lit 0))) (N - 0)).costN? 0 env []
      = some ({ cliff := N } : Cost) := by
    rw [cost_unrollAsc_const env [] 0 ({ cliff := 1 } : Cost) (fun _ => rfl) (N - 0)]
    simp
  show (Circ.seq
      (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt pG [] (F+4) (("i", 0+k) :: env)
          (Circ.CX (GExpr.add (GExpr.lit D) (GExpr.var "i")) (GExpr.lit A))) (N - 0))
      (Circ.seq (Circ.H (GExpr.lit A))
        (Circ.seq (Circ.measure (GExpr.lit A) (GExpr.lit CB))
          (Circ.cif (GExpr.lit CB)
            (Circ.seq
              (FormalRV.QParam.unrollAsc
                (fun k => FormalRV.QParam.elabAt pG [] (F+1) (("i", 0+k) :: env)
                  (Circ.Rz (GExpr.add (GExpr.lit D) (GExpr.var "i")) (GExpr.lit 0))) (N - 0))
              (Circ.X (GExpr.lit A))))))).costN? 0 env [] = _
  have hcif : (Circ.cif (GExpr.lit CB)
      (Circ.seq
        (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt pG [] (F+1) (("i", 0+k) :: env)
            (Circ.Rz (GExpr.add (GExpr.lit D) (GExpr.var "i")) (GExpr.lit 0))) (N - 0))
        (Circ.X (GExpr.lit A)))).costN? 0 env [] = some ({ cliff := N + 1 } : Cost) := by
    show (Circ.seq
        (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt pG [] (F+1) (("i", 0+k) :: env)
            (Circ.Rz (GExpr.add (GExpr.lit D) (GExpr.var "i")) (GExpr.lit 0))) (N - 0))
        (Circ.X (GExpr.lit A))).costN? 0 env [] = _
    refine Eq.trans (cost_seq hRz (show Circ.cost? env [] (Circ.X (GExpr.lit A))
        = some ({ cliff := 1 } : Cost) from rfl)) ?_
    simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
    try and_intros
    all_goals first | trivial | omega
  refine Eq.trans (cost_seq hCX (cost_seq
    (show Circ.cost? env [] (Circ.H (GExpr.lit A)) = some ({ cliff := 1 } : Cost) from rfl)
    (cost_seq
      (show Circ.cost? env [] (Circ.measure (GExpr.lit A) (GExpr.lit CB))
        = some ({ meas := 1 } : Cost) from rfl) hcif))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  try and_intros
  all_goals first | trivial | omega

theorem gadgetPaper_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK gadgetPaperR pGD F c
      { t := 0, toff := 0, cliff := 2*N + 2, rot := 0, meas := 1 } := by
  intro key val hmem
  rw [gadgetPaper_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 2*N + 2)
      (valN_add pGD F c _ _ (2*N) 2
        (valN_mul pGD F c _ _ 2 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
        (valN_lit _ _ _ _))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · trivial

theorem gadgetPaper_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 2*N + 2) :
    ¬ specCostOK gadgetPaperR pGD F c k := by
  intro h
  have hcol := gadgetPaper_specCostOK F c N hn
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 2))
      ∈ gadgetPaperR.resource := by rw [gadgetPaper_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hcol _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-- ⚠ INHABITED — and `2*n + 1` is the interesting wrong number: it is what dropping the `X` inside
    the `when` gives.  At `n = 3` the row is `8` and refuses `7`. -/
theorem gadgetPaper_refutes_the_missing_X (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK gadgetPaperR pGD F c { cliff := 7 } :=
  gadgetPaper_refutes_a_wrong_clifford F c 3 hn { cliff := 7 } (by decide)


/-! ## §9 ★★★★★ `rungCell` — **CLOSED 2026-08-25.**  THE `.prog` LINE WAS THE SUSPECT AFTER ALL

`rungCell` is `ctrl (base+1+k): Rz(base, k+1)`.  `Circ.cost?` reaches ONE arm and only one: `.ctrl`
costs its body at one more control, and `costN? 1` on an `.Rz` is `crzCost` of the `Rz`'s OWN index
— here `k + 1`.  Since `k + 1 ≠ 0`, `crzCost`'s `CZ` arm is UNREACHABLE from this gadget:

    crzCost (k+1) = rzCost (k+2) + rzCost (k+2) + { cliff := 2 }

    k = 0 → rzCost 2 = { t := 1 },   twice  ⇒  { t := 2, cliff := 2 }
    k ≥ 1 → rzCost (k+2), k+2 ≥ 3           ⇒  { rot := 2, cliff := 2 }

⚠⚠⚠ **THIS SECTION USED TO READ "THE ROW IS RIGHT AND THE COST MODEL IS WRONG".  RETRACTED.**  It
shipped `rungCell_circuit_refutes_the_declared_rot`, now DELETED, because the statement it refuted
is no longer in the `.prog`.  The old line was

    t: (if k = 0 then 3 else 0),   clifford: 2,   rot: 3

and the defence was that `3` is the true EMISSION: `rzCtrlCost`'s docstring census, *"a single
`embedU` holding the 5-leaf term `Rz(λ/2) cq ⨾ CNOT ⨾ Rz(−λ/2) ct ⨾ CNOT ⨾ Rz(λ/2) ct` — 3 `app1`
+ 2 `app2`"*, against `crzCost`'s two rotations (the filed defect
`crzCost-undercounts-by-one-rotation`).

★★ **THE DEFENCE DOES NOT SURVIVE `k = 0`, AND THE OLD SECTION NEVER MEASURED THAT POINT.**  The
three `app1`s carry the HALVED angle — index `(k+1) + 1 = k + 2` — and `rzCost` classifies BY
INDEX (that is its entire purpose).  So under the three-rotation model the row is

    k = 0 → 3 × rzCost 2       = { t := 3 }    + { cliff := 2 }   ⇒  rot 0, NOT 3
    k ≥ 1 → 3 × rzCost (k+2)   = { rot := 3 }  + { cliff := 2 }   ⇒  t   0

— and the old line declared `t: 3` **and** `rot: 3` at the SAME point `k = 0`: **six
rotation-class leaves out of a five-leaf term that has three.**  No model in this tree produces
that number.  The line was not "the emission"; it was the emission's `k ≥ 1` arm with an
unconditional `rot` that double-counts the `k = 0` arm.  `§9b`'s
`the_old_line_double_counted_at_k_zero` is that argument as arithmetic.

★ **WHAT DID NOT MOVE.**  `crzCost` and `rzCost` are frozen leaf prices — `crzCost 0 = 3` is read
by every `CZ`/`cphase` in the tree, and the last time a `CZ` price moved it moved nineteen columns.
This row closed with the leaf prices untouched.  The `crzCost`-vs-`rzCtrlCost` disagreement is
REAL, is NOT repaired here, and is still shipped as arithmetic in §9c.

⚠ `ops: 5` and `depth: 4` are still written against the five-leaf form and are NOT corrected here.
`specCostOK` dispatches both to `True` — they belong to `specLayeringOK`, a separate obligation —
so they are DECORATION in this file and no claim below rests on them.  Flagged, not repaired. -/

qparmspec_def rungCellR from
  "FormalRV/Examples/Primer/01_primer.prog" for "rungCell"

/-- ⚠ READ OFF `#eval repr rungCellR.resource`, not transcribed.  BOTH the `t` and the `rot` value
    are now `iteCmp`s on `k`, and they take OPPOSITE arms. -/
theorem rungCell_resource_is_the_parse :
    rungCellR.resource
      = [(ResKey.toffoli, SExpr.lit 0),
         (ResKey.t, SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0)
           (SExpr.lit 2) (SExpr.lit 0)),
         (ResKey.clifford, SExpr.lit 2),
         (ResKey.rot, SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0)
           (SExpr.lit 0) (SExpr.lit 2)),
         (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 4),
         (ResKey.width, SExpr.lit 2), (ResKey.ops, SExpr.lit 5)] := rfl

theorem rungCell_resource_is_not_empty : rungCellR.resource ≠ [] := by
  rw [rungCell_resource_is_the_parse]; simp

/-- ★★★★★ **THE CIRCUIT'S PRICE — `crzCost` AT THE ROW'S OWN INDEX.**  `.ctrl` costs its body at
    ONE MORE control, and `costN? 1` on an `.Rz` is `crzCost` of the Rz's own index, here `k + 1`. -/
theorem rungCell_cost (F B K : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 3) env
        (Circ.call "rungCell" [GExpr.lit B, GExpr.lit K] MapExpr.idM))
      = some (crzCost (K + 1)) := rfl

/-- ⚠⚠⚠ **AT `k ≥ 1` THE CIRCUIT COSTS TWO ROTATIONS AND THE ROW DECLARES THREE.** -/
theorem rungCell_cost_at_one (F B : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 3) env
        (Circ.call "rungCell" [GExpr.lit B, GExpr.lit 1] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 2, rot := 2, meas := 0 } := rfl

/-- ⚠⚠⚠ **AND AT `k = 0` IT COSTS TWO `T`s AND THE ROW DECLARES THREE.** -/
theorem rungCell_cost_at_zero (F B : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt pG [] (F + 3) env
        (Circ.call "rungCell" [GExpr.lit B, GExpr.lit 0] MapExpr.idM))
      = some { t := 2, toff := 0, cliff := 2, rot := 0, meas := 0 } := rfl

/-! ### §9a THE ROW IS MET — BOTH ARMS OF ITS OWN `iteCmp`, SEPARATELY

⚠⚠ ONE ARM IS NOT THE ROW.  The block's `t` and `rot` are both `if k = 0 …`, and they take
OPPOSITE arms, so a proof at `k ≥ 1` alone leaves the `k = 0` point — the one the old section never
measured — unchecked.  Both are below, each against the `Circ.cost?` value §9 computed. -/

/-- ★★★★★ **AT `k ≥ 1` THE ROW IS EXACTLY `crzCost (k+1) = { rot := 2, cliff := 2 }`.**
    ⚠ `t` takes the ELSE arm (`0`) and `rot` takes the ELSE arm (`2`) — opposite values, same
    hypothesis. -/
theorem rungCell_specCostOK_at_succ (F : Nat) (c : Ctx) (K : Nat)
    (hk : c.lookupVar "k" = (((K + 1) : ℕ) : ℂ)) :
    specCostOK rungCellR pGD F c { t := 0, toff := 0, cliff := 2, rot := 2, meas := 0 } := by
  intro key val hmem
  rw [rungCell_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · -- ⚠ `t` is `if k = 0 then 2 else 0`, and `k = K + 1` takes the ELSE arm.
    exact toI_of_natCast_eq (m := 0)
      (valN_iteCmp_eq pGD F c _ _ _ _ (K+1) 0 0
        (by rw [evalF_var_any]; exact hk) (evalF_lit_any _ _ _ 0)
        (fun h => absurd h (by omega)) (fun _ => evalF_lit_any _ _ _ 0))
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · -- ⚠ `rot` is `if k = 0 then 0 else 2` — the SAME hypothesis, the ELSE arm, value `2`.
    exact toI_of_natCast_eq (m := 2)
      (valN_iteCmp_eq pGD F c _ _ _ _ (K+1) 0 2
        (by rw [evalF_var_any]; exact hk) (evalF_lit_any _ _ _ 0)
        (fun h => absurd h (by omega)) (fun _ => evalF_lit_any _ _ _ 2))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial

/-- ★★★★★ **AT `k = 0` THE ROW IS EXACTLY `crzCost 1 = { t := 2, cliff := 2 }`** — the point the
    retracted section never measured, and the one that refuted its defence. -/
theorem rungCell_specCostOK_at_zero (F : Nat) (c : Ctx)
    (hk : c.lookupVar "k" = ((0 : ℕ) : ℂ)) :
    specCostOK rungCellR pGD F c { t := 2, toff := 0, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [rungCell_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · -- `t` takes the THEN arm: two `T`s, because the halved index is `k + 2 = 2`.
    exact toI_of_natCast_eq (m := 2)
      (valN_iteCmp_eq pGD F c _ _ _ _ 0 0 2
        (by rw [evalF_var_any]; exact hk) (evalF_lit_any _ _ _ 0)
        (fun _ => evalF_lit_any _ _ _ 2) (fun h => absurd rfl h))
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · -- `rot` takes the THEN arm: ZERO.  A `T` is not a `rot`, and the old line charged both.
    exact toI_of_natCast_eq (m := 0)
      (valN_iteCmp_eq pGD F c _ _ _ _ 0 0 0
        (by rw [evalF_var_any]; exact hk) (evalF_lit_any _ _ _ 0)
        (fun _ => evalF_lit_any _ _ _ 0) (fun h => absurd rfl h))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial

/-- ⚠⚠ **THE NEGATIVE CONTROL, AT AN ARBITRARY `Cost`.**  At `k = K + 1` the block PINS `rot` to
    `2`, so every cost whose `rot` is anything else is REFUSED.  Without this the row is
    green-and-dead: `specCostOK` is a `∀ (k,v) ∈ resource`, and a row that accepts everything
    proves nothing. -/
theorem rungCell_refutes_a_wrong_rot (F : Nat) (c : Ctx) (K : Nat)
    (hk : c.lookupVar "k" = (((K + 1) : ℕ) : ℂ)) (cost : Cost) (hne : cost.rot ≠ 2) :
    ¬ specCostOK rungCellR pGD F c cost := by
  intro h
  have hmem : (ResKey.rot, SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0)
      (SExpr.lit 0) (SExpr.lit 2)) ∈ rungCellR.resource := by
    rw [rungCell_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 : SExpr.evalF pGD F c (SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0)
      (SExpr.lit 0) (SExpr.lit 2)) = ((2 : ℕ) : ℂ) :=
    valN_iteCmp_eq pGD F c _ _ _ _ (K+1) 0 2
      (by rw [evalF_var_any]; exact hk) (evalF_lit_any _ _ _ 0)
      (fun h => absurd h (by omega)) (fun _ => evalF_lit_any _ _ _ 2)
  rw [← toI_of_natCast_eq (m := 2) h2] at h1
  exact hne (by exact_mod_cast h1)

/-- ⚠⚠ **AND AT `k = 0` THE BLOCK PINS `t` TO `2`.**  The two arms need two controls; a control on
    one arm cannot see a defect in the other. -/
theorem rungCell_refutes_a_wrong_t_at_zero (F : Nat) (c : Ctx)
    (hk : c.lookupVar "k" = ((0 : ℕ) : ℂ)) (cost : Cost) (hne : cost.t ≠ 2) :
    ¬ specCostOK rungCellR pGD F c cost := by
  intro h
  have hmem : (ResKey.t, SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0)
      (SExpr.lit 2) (SExpr.lit 0)) ∈ rungCellR.resource := by
    rw [rungCell_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 : SExpr.evalF pGD F c (SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0)
      (SExpr.lit 2) (SExpr.lit 0)) = ((2 : ℕ) : ℂ) :=
    valN_iteCmp_eq pGD F c _ _ _ _ 0 0 2
      (by rw [evalF_var_any]; exact hk) (evalF_lit_any _ _ _ 0)
      (fun _ => evalF_lit_any _ _ _ 2) (fun h => absurd rfl h)
  rw [← toI_of_natCast_eq (m := 2) h2] at h1
  exact hne (by exact_mod_cast h1)

/-- ⚠ INHABITED, AND `3` IS THE INTERESTING WRONG NUMBER — it is the OLD `.prog` line, and what
    `rzCtrlCost`'s three-rotation census charges.  The corrected row REFUSES it. -/
theorem rungCell_refutes_the_old_three_rotation_row (F : Nat) (c : Ctx) (K : Nat)
    (hk : c.lookupVar "k" = (((K + 1) : ℕ) : ℂ)) :
    ¬ specCostOK rungCellR pGD F c { t := 0, toff := 0, cliff := 2, rot := 3, meas := 0 } :=
  rungCell_refutes_a_wrong_rot F c K hk _ (by decide)

/-- ⚠ INHABITED AT `k = 0` — the old line's `t: 3` is refused too. -/
theorem rungCell_refutes_the_old_three_t_row (F : Nat) (c : Ctx)
    (hk : c.lookupVar "k" = ((0 : ℕ) : ℂ)) :
    ¬ specCostOK rungCellR pGD F c { t := 3, toff := 0, cliff := 2, rot := 0, meas := 0 } :=
  rungCell_refutes_a_wrong_t_at_zero F c hk _ (by decide)

/-! ### §9b ★★ WHY THE OLD LINE WAS WRONG **UNDER ITS OWN DEFENCE** -/

/-- ★★★★ **THE RETRACTION, AS ARITHMETIC.**  The three ABC `app1`s carry the HALVED angle, index
    `(k+1)+1 = k+2`; at `k = 0` that is index `2`, which `rzCost` classifies as `T`.  So even the
    THREE-rotation emission model puts `t = 3` and `rot = 0` at `k = 0`.  The old line declared
    `t: 3` AND `rot: 3` there — `3 + 3 = 6` rotation-class leaves charged for a term whose census
    is `3`.  **No model in this tree produces `6`.** -/
theorem the_old_line_double_counted_at_k_zero :
    3 * (rzCost 2).t = 3 ∧ 3 * (rzCost 2).rot = 0
      ∧ 3 * (rzCost 5).rot = 3 ∧ 3 * (rzCost 5).t = 0
      ∧ 3 + 3 ≠ 3 := by decide

/-! ### §9c ⚠⚠ THE `crzCost` / `rzCtrlCost` DISAGREEMENT — STILL REAL, STILL NOT REPAIRED

Closing the row did NOT close this.  Two functions in `GateLang.lean` price the SAME lowering arm:

  * `crzCost k = rzCost (k+1) + rzCost (k+1) + { cliff := 2 }` — **2 rotations + 2 CNOTs**.
  * `rzCtrlCost k = blocksCost (ctrlBlocks k (3, 2))` — census **3 `app1` + 2 `app2`**.

`crzCost` is what `Circ.cost?` calls and what every `resource` line in the tree is an obligation
about, so the rows are stated against it; the disagreement is filed as
`crzCost-undercounts-by-one-rotation` and is a scoped decision for whoever owns the cost model. -/

/-- ⚠⚠⚠ **THE MODEL CONTRADICTS ITSELF, AS ARITHMETIC.**  `rzCtrlCost 0` is the SAME innermost arm
    under one further control, and its census `(3, 2)` charges THREE `controlled_R` blocks — `4`
    rotations each, so `12`.  `crzCost` charges `2`.  Three blocks against two: the missing
    rotation is the one on the CONTROL wire. -/
theorem crzCost_prices_two_rotations_where_the_census_says_three :
    (crzCost 4).rot = 2 ∧ (rzCtrlCost 0).rot = 12 ∧ 12 = 4 * 3 := by decide

#print axioms nparH_cost
#print axioms hLayer_cost
#print axioms rzLadder_cost
#print axioms djOracle_cost
#print axioms djOracle_specCostOK
#print axioms gadgetPaper_cost
#print axioms gadgetPaper_specCostOK
#print axioms rungCell_cost
#print axioms rungCell_specCostOK_at_succ
#print axioms rungCell_specCostOK_at_zero
#print axioms rungCell_refutes_a_wrong_rot
#print axioms rungCell_refutes_a_wrong_t_at_zero
#print axioms the_old_line_double_counted_at_k_zero


end FormalRV.Examples.Primer.Resource
