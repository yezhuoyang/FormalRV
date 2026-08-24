/-
  FormalRV.QParamSpec.CorpusArithModMult — ★★★★★
  **`FormalRV/Arithmetic/ModMult/modmult.prog`, BOUND TO LEAN.**

  ★ ⚠ THIS FILE SITS ON THE **CUCCARO** LAYOUT, NOT THE GIDNEY ONE.  `modmult.prog` opens with
  `use ../Adder/cuccaro.prog` and its steps call `ccCtrlModAddConst`, so the register is
  **stride-2** (base = carry-in, `base+2i+1` = target, `base+2i+2` = read) — NOT the stride-3
  layout of `CorpusArithModularAdder`.  Reading a band here against that file's `3*k` convention
  would silently be about different wires.

  ★★ `CorpusRail` §S WAS WRITTEN FOR THIS FILE.  Its own banner names `swapAccMult` as one of the
  three rows that are "the same loop of three-CNOT swaps over DIFFERENT wire maps".  So the swap
  cell and the swap fold are already on the rail and must not be re-derived here.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.  After editing
  `modmult.prog`, change THIS file or the constants below keep the OLD parse.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.CorpusArithCuccaro

namespace FormalRV.QParamSpec.CorpusArithModMult

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusArithCuccaro
open FormalRV.BQAlgo

/-! ## §1 THE FILE, AS A PARSE -/

prog_env mmGadgets from "FormalRV/Arithmetic/ModMult/modmult.prog"
qparmspec_defs mmDefs from "FormalRV/Arithmetic/ModMult/modmult.prog"

qparmspec_def mmQubitSwapReq from
  "FormalRV/Arithmetic/ModMult/modmult.prog" for "mmQubitSwap"

/-- ⚠ ANTI-DRIFT: 5 own gadgets plus the 23 read through `use ../Adder/cuccaro.prog`.
    A gadget added on either side breaks the build HERE rather than silently changing a row. -/
theorem mmGadgets_count : mmGadgets.length = 28 := rfl

theorem mmQubitSwapReq_present :
    (mmQubitSwapReq.assumes.isSome && mmQubitSwapReq.ensures.isSome) = true := rfl

/-! ## §2 `mmQubitSwap` — THE THREE-CNOT SWAP, and its action is §S's `swapAct`

★ The `.prog` writes `CX(x,y) ; CX(y,x) ; CX(x,y)`, which is the textbook swap.  §S already has
`swapAct` (the assignment) and `swapCell_basis` (the `c_eval` fact) — this section supplies the
`Gate.applyNat` form that §12c needs, and nothing else. -/

def mmSwapG (x y : Nat) : Gate :=
  Gate.seq (Gate.CX x y) (Gate.seq (Gate.CX y x) (Gate.CX x y))

theorem mmQubitSwap_lower (dim x y : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmGadgets [] 2 env
        (Circ.call "mmQubitSwap" [GExpr.lit x, GExpr.lit y] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gateCom dim (mmSwapG x y)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := mmGadgets) (aenv := []) (f := 1) (env := env)
        (n := "mmQubitSwap") rfl [GExpr.lit x, GExpr.lit y] rfl]
  exact congrArg some (by simp only [Nat.zero_add]; rfl)

/-- ★★★★★ **THE PARSE OF `mmQubitSwap` ACTS AS §S's `swapAct`.**
⚠ `x ≠ y` is REQUIRED and the spec supplies it.  At `x = y` the three CNOTs are self-loops and the
gate is not a swap at all — the same `CX(q,q)` degeneracy that `gidLast` had at `i = 0`. -/
theorem mmSwapG_applyNat (x y : Nat) (hne : x ≠ y) (f : BasisFn) :
    Gate.applyNat (mmSwapG x y) f = swapAct x y f := by
  funext w
  -- `applyNat (CX c t) f = update f t (xor (f t) (f c))` (`Arithmetic/Correctness.lean:193`),
  -- and `update` is an `if … = …`, so after unfolding everything is a nest of decidable `if`s.
  -- ⚠ HAND-DRIVING THE `if`s DOES NOT WORK: `simp only [update]` rewrites `w = w` to `True` but
  --   leaves `if True then …`, so every `if_pos rfl` written against it fails to match.  The
  --   three-wire case split plus `simp_all` is what closes it; the residue is one `Bool` identity,
  --   `f x ^^ (f y ^^ f x) = f y`, which the `cases` tail discharges.
  simp only [mmSwapG, Gate.applyNat, update, swapAct]
  by_cases hwx : w = x <;> by_cases hwy : w = y <;> simp_all <;>
    cases f x <;> cases f y <;> simp_all

/-- ⚠⚠ ANTI-VACUITY: the swap COMPUTES and actually EXCHANGES — a witness where both wires held
    the same bit would be met by the identity and would prove nothing. -/
theorem mmSwapG_applyNat_is_satisfiable :
    Gate.applyNat (mmSwapG 0 1) (fun k => k == 0) 0 = false
    ∧ Gate.applyNat (mmSwapG 0 1) (fun k => k == 0) 1 = true := by
  constructor <;> rw [mmSwapG_applyNat 0 1 (by decide)] <;> rfl

end FormalRV.QParamSpec.CorpusArithModMult
