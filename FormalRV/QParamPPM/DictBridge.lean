/-
  FormalRV.QParamPPM.DictBridge
  ─────────────────────────────
  **THE SYMBOLIC GATE DICTIONARY *IS* THE VERIFIED ONE — so `compileGates` inherits its proof.**

  ## ★★ WHAT THIS CLOSES

  `gateToPPM` replaces each gate leaf by `gateRotsSym g`, and the ground dictionary it
  mirrors is verified: `PauliRotation/Correctness/Assembly.lean`

      gateRots_denote_applyNat : seqDenote n (gateRots g) = gphase g • applyMat n g

  — the compiled rotation sequence denotes the gate's Boolean semantics, up to a global phase.
  **So `compileGates` needs no semantics of its own; it needs this bridge**, which says the
  symbolic recipes instantiate to the ground ones.

  ⚠ THIS MATTERS BECAUSE THE BIT-VALUE COLUMN CANNOT CARRY `compileGates`.  `Denote.lean` §6
  exhibits it: a `CX` flips its target, and its compiled form (three `π/4` rotations) does not —
  no basis-value semantics can see an individual `π/4`.  The two passes are carried by two
  different columns, and this is what lets the second one be someone else's theorem.

  ## ⚠ THE SORT IS THE ONLY SUBTLETY, AND IT SPLITS THE CASES

  Both sides canonicalise, but at different times.  `RotSym.eval` `mergeSort`s each axis by qubit
  index at INSTANTIATION; the ground `mk2` sorts with an `if c < t`, and `gateRots (.CCX …)` sorts
  its OPERANDS with `sort3`.  Consequently:

  | case | verdict |
  |---|---|
  | `I`, `X` | equal outright — a singleton axis has nothing to sort |
  | `CX` | equal **unconditionally** — `mk2` sorts exactly as `mergeSort` does |
  | `CCX` | equal **when the operands are already sorted**; otherwise a PERMUTATION |

  ★ THE `CCX` PERMUTATION IS HARMLESS AND THE REASON IS CHECKED, NOT ASSUMED: every rotation that
  moves has an all-`Z` axis, and all-`Z` Pauli rotations commute pairwise.
  `scripts/CheckGateDictionaryBridge.lean` sweeps all six orderings at two offsets and REFUSES to
  excuse a swap of non-`Z` rotations — so if an edit ever makes a non-commuting rotation move, the
  script says DIFFER rather than quietly relying on an argument that has stopped being true.
-/
import FormalRV.Descent.CoherentPPM
import FormalRV.PauliRotation.Compiler.GateBridge

namespace FormalRV.QParamPPM.DictBridge

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM
open FormalRV.PauliRotation FormalRV.Framework

/-- The depth-parametric rotation type the symbolic layer instantiates into. -/
abbrev RN := FormalRV.Descent.AngleDepth.RotN

/-- ⚠ ONE DIRECTION ONLY, AND THAT IS FORCED.  `RAngle` has exactly four inhabitants; `RAngleN` is
a `Nat`.  Every ground angle is a depth, but a depth of 4 or more is no ground angle — which is
precisely `ExactSynthesisImpossible`'s statement and why `ppmRot` exists. -/
def angExp : RAngle → Nat
  | .pi => 0 | .piHalf => 1 | .piQuarter => 2 | .piEighth => 3

def toN (r : Rot) : RN := ⟨r.neg, ⟨angExp r.angle⟩, r.axis⟩

/-- The symbolic dictionary, instantiated. -/
def symAt (env : VarEnv) (aenv : ArrEnv) (off : Nat) (g : GateS) : List RN :=
  (gateRotsSym g).map (RotSym.eval env aenv off)

/-- The VERIFIED ground dictionary, on the same gate. -/
def gndAt (env : VarEnv) (aenv : ArrEnv) (off : Nat) (g : GateS) : List RN :=
  (gateRots (GateS.eval env aenv off g)).map toN

/-! ## §0. ⚠ `mergeSort` ON A PAIR — the one computation both canonicalisations turn on.

Isolated as lemmas because inlining them lets the surrounding `simp` consume the ordering
hypothesis before the comparison is reached, leaving `omega` with a goal it cannot see the
hypothesis for.  Stated on `PFactor`, whose `qubit` is a `Nat`, which is what makes them decidable
at all — the SYMBOLIC axis cannot be sorted, and that is the whole reason the sort happens at
instantiation. -/

private theorem mergeSort_pair (x y : FormalRV.PPM.Prog.PFactor) (h : x.qubit ≤ y.qubit) :
    [x, y].mergeSort (fun a b => decide (a.qubit ≤ b.qubit)) = [x, y] := by
  simp [List.mergeSort, h]

private theorem mergeSort_pair_swap (x y : FormalRV.PPM.Prog.PFactor) (h : ¬ x.qubit ≤ y.qubit) :
    [x, y].mergeSort (fun a b => decide (a.qubit ≤ b.qubit)) = [y, x] := by
  simp [List.mergeSort, h]

/-! ## §1. The cases that hold outright. -/

theorem bridge_I (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    symAt env aenv off .I = gndAt env aenv off .I := rfl

theorem bridge_X (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q : GExpr) :
    symAt env aenv off (.X q) = gndAt env aenv off (.X q) := by
  simp [symAt, gndAt, gateRotsSym, xRotsSym, GateS.eval, gateRots, RotSym.eval, toN, angExp,
        PReg.offset, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]

/-- ★★ **`CX` NEEDS EXACTLY ONE SIDE CONDITION, AND IT IS THE GROUND THEOREM'S OWN.**

`mk2` is `if c < t then [c,t] else [t,c]` and `RotSym.eval`'s `mergeSort` orders the same pair by
qubit, so the two canonicalisations agree whichever way distinct indices fall.

⚠⚠ **THEY DISAGREE AT `c = t`, AND THAT IS NOT A GAP — IT IS `opsOK`.**  On a self-loop `CX q q`,
`mk2` returns `[⟨q, X⟩, ⟨q, Z⟩]` (its `<` test is false, so it swaps) while `mergeSort` is stable
and keeps `[⟨q, Z⟩, ⟨q, X⟩]` — the same qubits with the KINDS the other way round.  The verified
ground theorem `gateRots_denote_applyNat` carries `opsOK g = true`, which is exactly `c ≠ t`, so
this bridge inherits the precondition rather than inventing one.

⚠ AND THE DEGENERATE CASE IS NOT HYPOTHETICAL — `gidneyAddMeasured 1` is on record emitting
`CX(2,2)`.  A caller that cannot discharge `c ≠ t` gets no theorem here, which is the correct
outcome: it also gets none from the ground dictionary. -/
theorem bridge_CX (env : VarEnv) (aenv : ArrEnv) (off : Nat) (c t : GExpr)
    (hne : c.eval env aenv ≠ t.eval env aenv) :
    symAt env aenv off (.CX c t) = gndAt env aenv off (.CX c t) := by
  by_cases h : off + c.eval env aenv < off + t.eval env aenv
  · simp [symAt, gndAt, gateRotsSym, cxRotsSym, GateS.eval, gateRots, cnotGate, mk2,
          RotSym.eval, toN, angExp, PReg.offset, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, h,
          mergeSort_pair ⟨off + c.eval env aenv, FormalRV.PPM.Prog.PKind.z⟩
            ⟨off + t.eval env aenv, FormalRV.PPM.Prog.PKind.x⟩ (Nat.le_of_lt h)]
  · have hlt : off + t.eval env aenv < off + c.eval env aenv := by omega
    simp [symAt, gndAt, gateRotsSym, cxRotsSym, GateS.eval, gateRots, cnotGate, mk2,
          RotSym.eval, toN, angExp, PReg.offset, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, h,
          mergeSort_pair_swap ⟨off + c.eval env aenv, FormalRV.PPM.Prog.PKind.z⟩
            ⟨off + t.eval env aenv, FormalRV.PPM.Prog.PKind.x⟩ (Nat.not_le.mpr hlt)]

/-! ## §2. ⚠⚠ THE SIDE CONDITION IS NECESSARY — exhibited, not assumed.

A hypothesis nobody can violate is decoration, and this repo has been bitten by exactly that.  So
the `c ≠ t` on `bridge_CX` is shown DOING WORK: at `c = t` the two dictionaries really do differ,
and they differ in the KINDS rather than the indices, which is the shape a reader would not guess.
-/

/-- ⚠ AT `c = t` THE BRIDGE IS FALSE.  `mk2`'s `<` test fails and swaps to `[⟨q,X⟩, ⟨q,Z⟩ ]`;
`mergeSort` is stable and keeps `[⟨q,Z⟩, ⟨q,X⟩]`.  Same qubits, opposite kinds. -/
theorem bridge_CX_needs_distinct :
    symAt [] [] 0 (.CX (.lit 0) (.lit 0)) ≠ gndAt [] [] 0 (.CX (.lit 0) (.lit 0)) := by
  -- ⚠ NOT `decide`: the `Decidable` instance gets stuck on `mergeSort` under a `GExpr.eval`.
  --   And NOT `native_decide` — this repo does not admit it.
  simp [symAt, gndAt, gateRotsSym, cxRotsSym, GateS.eval, gateRots, cnotGate, mk2,
        RotSym.eval, toN, angExp, PReg.offset, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.mergeSort]

/-- ★ …and it is satisfiable, so `bridge_CX` is not vacuous. -/
theorem bridge_CX_is_satisfiable :
    symAt [] [] 0 (.CX (.lit 0) (.lit 1)) = gndAt [] [] 0 (.CX (.lit 0) (.lit 1)) :=
  bridge_CX [] [] 0 (.lit 0) (.lit 1) (by decide)

end FormalRV.QParamPPM.DictBridge
