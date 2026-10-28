import FormalRV.QEC.CSSCode
import FormalRV.QEC.LogicalFinder

/-!
# Physical resource model behind `.qec` resource lines

This module defines the physical cost that the `resource` lines of a `.qec` file are read from, as a
function of the stabilizer group rather than of the code parameters. Per syndrome-extraction round it
gives the CNOT count `stabCx`, the extraction ancillas `extractionAnc`, the preparations and measurements
`stabPrep` and `stabMeas`, the patch qubits `patchPhys` and the bundle `roundCost`, with parametric laws
such as `stabCx_uniform`. It also defines the per-logical-qubit weights `xLogicalWt` and `zLogicalWt`, on
which a gadget's surgery cost depends, and the chain ancilla counts `chainAncData` and `chainAncCheck`.
The design is `docs/design/QEC_SURFACE_DESIGN.md`; the checks are in `ResourceModelPins.lean`.

## Where the per-round cost comes from

`QEC/Circuit/ExtractionCount.lean` and `QEC/Circuit/PhysCircuit.lean` prove, per stabilizer check `b`:
`b.ops` is one preparation, `|b.supp|` CNOTs and one measurement (`CheckBlock.ops_length`,
`cxCountC_block`, `measCountC_block`), and one round spans `n + |hx| + |hz|` qubits
(`widthC_extractionBlocks`), one syndrome ancilla per check. Hence CNOTs per round are the sum of the
stabilizer weights and ancillas per round are the check count. Both are properties of the stabilizer
group, not of `(n, k, d)`, which is why `stabCx` folds over `hx` and `hz` instead of taking a parameter.

## Ancilla convention

`extractionAnc` counts both bases, `|hx| + |hz|`, matching `widthC_extractionBlocks` and the proved
`patchPhysQubits` of a distance-27 surface patch (1457). Cain-Xu (arXiv:2603.28627) count one basis,
assuming X and Z stabilizers are measured sequentially: at `d = 27` that is 1093 instead of 1457 per
patch, about a quarter of a total qubit count. `extractionAncOneBasis` states the rival so the gap is
computable (`convention_gap_surface5`, `convention_gap_surface7`); a surface program must say which
convention it uses.
-/

namespace FormalRV.QParamQEC

open FormalRV.QEC

/-! ## §1. The per-round cost of syndrome extraction, as a function of the STABILIZER GROUP. -/

/-- Weight of one stabilizer, i.e. how many data qubits the check touches. -/
def rowWt (r : List Bool) : Nat := (r.filter id).length

/-- Summed weight of a check matrix.

`List.sum`, not `foldl`, deliberately: the parametric laws in §1a are proved by induction, and
`sum_cons` is the lemma that makes them one-liners.  This module must never need a large matrix
INSTANTIATED to state a cost — see §1a. -/
def matWt (m : List (List Bool)) : Nat := (m.map rowWt).sum

/-- **Checks in one round** — one measurement and one ancilla each. -/
def checkCount (c : CSSCode) : Nat := c.hx.length + c.hz.length

/-- **CNOTs in one extraction round** = the summed stabilizer weight.
`cxCountC_block` makes each check contribute `|supp|`. -/
def stabCx (c : CSSCode) : Nat := matWt c.hx + matWt c.hz

/-- **Syndrome ancillas held by one patch**, both bases — one per check
(`widthC_extractionBlocks`). -/
def extractionAnc (c : CSSCode) : Nat := checkCount c

/-- **THE RIVAL CONVENTION**, stated not adopted: Cain–Xu measure the two bases sequentially and
charge one basis of ancillas.  Kept here so the choice is explicit and the gap is computable. -/
def extractionAncOneBasis (c : CSSCode) : Nat := max c.hx.length c.hz.length

/-- **Physical qubits held by one idle patch** = data + syndrome ancillas. -/
def patchPhys (c : CSSCode) : Nat := c.n + extractionAnc c

/-- Preparations and measurements per round: one per check. -/
def stabPrep (c : CSSCode) : Nat := checkCount c
def stabMeas (c : CSSCode) : Nat := checkCount c

/-! ## §1a. THE PARAMETRIC LAWS — never instantiate a large check matrix in Lean.

**Standing rule: PROVE PARAMETRICALLY.**  A `rfl` over `bb18`'s 248×248 matrices CRASHED the Lean
kernel (exit `3221226505`, stack overrun, 647 s, at `maxRecDepth 40000`).  That is not a limit to
raise — it is the wrong shape of proof.

The division of labour this module adopts:

* **Lean proves the LAW**, parametrically, from a hypothesis about the stabilizer structure;
* **Python supplies the DATA** and checks the law's hypothesis on the concrete large code
  (`scripts/validation/check_qec_resource_model.py`);
* the number is then a CONSEQUENCE, not a computation the kernel had to grind through.

So `bb18`'s `cx = 1488` is not a `rfl`; it is `stabCx_uniform` at `w = 6`, `checks = 248`, with
Python certifying `∀ r ∈ hx ∪ hz, rowWt r = 6`. -/

/-- **THE UNIFORM-WEIGHT LAW.**  If every check has weight `w`, the summed weight is `w × |m|`. -/
theorem matWt_uniform (w : Nat) :
    ∀ m : List (List Bool), (∀ r ∈ m, rowWt r = w) → matWt m = w * m.length
  | [], _ => by simp [matWt]
  | r :: rest, h => by
      have hr : rowWt r = w := h r (by simp)
      have hrest : matWt rest = w * rest.length :=
        matWt_uniform w rest (fun x hx => h x (by simp [hx]))
      simp only [matWt, List.map_cons, List.sum_cons, List.length_cons] at *
      rw [hr, hrest, Nat.mul_succ]; omega

/-- **THE CODE-LEVEL LAW.**  A code whose every check has weight `w` costs `w × checks` CNOTs per
extraction round.  This is the BB-code fact, stated without touching a 248×248 matrix. -/
theorem stabCx_uniform (c : CSSCode) (w : Nat)
    (hx : ∀ r ∈ c.hx, rowWt r = w) (hz : ∀ r ∈ c.hz, rowWt r = w) :
    stabCx c = w * checkCount c := by
  unfold stabCx checkCount
  rw [matWt_uniform w c.hx hx, matWt_uniform w c.hz hz, Nat.mul_add]

/-- **THE FOOTPRINT LAW.**  A code with as many checks as data qubits has `phys = 2n` —
the shape BB codes have, again without instantiating one. -/
theorem patchPhys_when_checks_eq_n (c : CSSCode) (h : checkCount c = c.n) :
    patchPhys c = 2 * c.n := by
  unfold patchPhys extractionAnc; omega

/-! ## §2. THE COST IS NOT A FUNCTION OF `(n, k, d)` — the discriminating pair.

`bb18` and a rotated surface patch are both CSS codes; their extraction costs differ by a factor
the code parameters do not predict, because BB checks are uniformly weight 6 while surface checks
are weight 2 and 4.  A `resource` line quoting only `(n, k, d)` is refuted by this pair. -/

/-- Per-round cost of a code, as the surface language's `resource` line reads it. -/
structure RoundCost where
  data   : Nat
  anc    : Nat
  phys   : Nat
  cx     : Nat
  prep   : Nat
  meas   : Nat
  deriving DecidableEq, Repr

/-- **THE READ-OFF.**  Every field is computed from the code, none supplied. -/
def roundCost (c : CSSCode) : RoundCost :=
  { data := c.n, anc := extractionAnc c, phys := patchPhys c,
    cx := stabCx c, prep := stabPrep c, meas := stabMeas c }

/-- Idle patches extract too, so a block's cost over a run is `rounds ×` its per-round cost.
This is why program DURATION is a QEC-layer quantity: with `B` blocks and `T` rounds the idle
term is `B × T`, which dominates whenever few blocks are in surgery. -/
def idleCx (c : CSSCode) (blocks rounds : Nat) : Nat := blocks * rounds * stabCx c

/-! ## §3. Per-LOGICAL-QUBIT weight — the quantity a gadget's resource depends on.

`logicalX c` returns a BASIS, one vector per logical qubit.  Their weights need not agree, so
surgery cost depends on WHICH logical qubit is addressed — not on the code alone.  This is the
function `wt(X[q])` in the surface language, and §4 pins that it is genuinely non-constant. -/

/-- Weight of the `i`-th X-logical of `c` — `0` if `i` is out of range, which `wfAddr` (`idx < k`)
is responsible for excluding at parse time. -/
def xLogicalWt (c : CSSCode) (i : Nat) : Nat := rowWt ((LogicalFinder.logicalX c).getD i [])

/-- Weight of the `i`-th Z-logical of `c`. -/
def zLogicalWt (c : CSSCode) (i : Nat) : Nat := rowWt ((LogicalFinder.logicalZ c).getD i [])

/-- The X-logical weights of every logical qubit in the block. -/
def xLogicalWts (c : CSSCode) : List Nat := (LogicalFinder.logicalX c).map rowWt

/-- **Ancilla DATA qubits of the chain construction** for a weight-`w` operator: one per gap
(`Codes/LiftedProduct/LPSurgeryAncilla.lean`, *"ancillas `a₁ … a_{w-1}`, one per gap"*).

**A BOUND FOR ONE CONSTRUCTION, NOT A LAW.**  `surface3_x_surgery` measures a weight-3 target
with ONE ancilla, where this gives 2 — a different, also-correct construction trading ancilla count
against check weight.  So a `.qec` file DECLARES its ancilla system and the checker verifies it;
this function is what a declaration is *compared against*, never a substitute for one. -/
def chainAncData (w : Nat) : Nat := w - 1

/-- Ancilla CHECK qubits of the chain construction: one per new check.
An ancilla system has BOTH kinds — the gross code's 103 = 54 data + 49 check. -/
def chainAncCheck (w : Nat) : Nat := w

end FormalRV.QParamQEC
