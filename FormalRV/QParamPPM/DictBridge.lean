import FormalRV.Descent.CoherentPPM
import FormalRV.PauliRotation.Compiler.GateBridge

/-!
# Bridge from the symbolic gate dictionary to the verified one

This module proves that the symbolic gate recipes `gateRotsSym` instantiate to the ground recipes
whose compiled rotations are verified by `gateRots_denote_applyNat`, so that `compileGates` inherits
that proof. `bridge_I`, `bridge_X` and `bridge_CX` give the cases, with `mergeSort_pair` handling
the order in which both sides sort a rotation's factors. `bridge_CX_needs_distinct` shows that the
`CX` case needs distinct wires, and `bridge_CX_is_satisfiable` that this side condition can hold.

The ground theorem (`PauliRotation/Correctness/Assembly.lean`) is

    gateRots_denote_applyNat : seqDenote n (gateRots g) = gphase g • applyMat n g

so `compileGates` needs no semantics of its own, only this bridge. The bit-value column cannot
carry `compileGates`: a `CX` flips its target, but no single one of the three `π/4` rotations it
compiles to maps basis states to basis states (`QParamPPM/Denote.lean` §6).

## Sorting

Both sides canonicalise, at different times: `RotSym.eval` `mergeSort`s each axis by qubit index at
instantiation, the ground `mk2` sorts with `if c < t`, and `gateRots (.CCX …)` sorts its operands
with `sort3`. So `I` and `X` agree outright (a singleton axis has nothing to sort), and `CX` agrees
whenever `c ≠ t`, which is the ground theorem's own `opsOK` precondition. `CCX` is not proved here:
it agrees when the operands are already sorted and is otherwise a permutation, harmless because
every rotation that moves has an all-`Z` axis and all-`Z` rotations commute pairwise. §3 evaluates
that case for every order of three wires.
-/

namespace FormalRV.QParamPPM.DictBridge

open FormalRV.QParam.GateLang FormalRV.Descent FormalRV.QParamPPM
open FormalRV.PauliRotation FormalRV.Core

/-- The depth-parametric rotation type the symbolic layer instantiates into. -/
abbrev RN := FormalRV.Descent.AngleDepth.RotN

/-- One direction only, and that is forced.  `RAngle` has exactly four inhabitants; `RAngleN` is
a `Nat`.  Every ground angle is a depth, but a depth of 4 or more is no ground angle — which is
precisely `ExactSynthesisImpossible`'s statement and why `ppmRot` exists. -/
def angExp : RAngle → Nat
  | .pi => 0 | .piHalf => 1 | .piQuarter => 2 | .piEighth => 3

def toN (r : Rot) : RN := ⟨r.neg, ⟨angExp r.angle⟩, r.axis⟩

/-- The symbolic dictionary, instantiated. -/
def symAt (env : VarEnv) (aenv : ArrEnv) (off : Nat) (g : GateS) : List RN :=
  (gateRotsSym g).map (RotSym.eval env aenv off)

/-- The verified ground dictionary, on the same gate. -/
def gndAt (env : VarEnv) (aenv : ArrEnv) (off : Nat) (g : GateS) : List RN :=
  (gateRots (GateS.eval env aenv off g)).map toN

/-! ## §0. `mergeSort` on a pair — the one computation both canonicalisations turn on.

Isolated as lemmas because inlining them lets the surrounding `simp` consume the ordering
hypothesis before the comparison is reached, leaving `omega` with a goal it cannot see the
hypothesis for.  Stated on `PFactor`, whose `qubit` is a `Nat`, which is what makes them decidable
at all — the symbolic axis cannot be sorted, and that is the whole reason the sort happens at
instantiation. -/

private theorem mergeSort_pair (x y : FormalRV.PPM.Prog.PFactor) (h : x.qubit ≤ y.qubit) :
    [x, y].mergeSort (fun a b => decide (a.qubit ≤ b.qubit)) = [x, y] := by
  simp [h]

private theorem mergeSort_pair_swap (x y : FormalRV.PPM.Prog.PFactor) (h : ¬ x.qubit ≤ y.qubit) :
    [x, y].mergeSort (fun a b => decide (a.qubit ≤ b.qubit)) = [y, x] := by
  simp [h]

/-! ## §1. The cases that hold outright. -/

theorem bridge_I (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    symAt env aenv off .I = gndAt env aenv off .I := rfl

theorem bridge_X (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q : GExpr) :
    symAt env aenv off (.X q) = gndAt env aenv off (.X q) := by
  simp [symAt, gndAt, gateRotsSym, xRotsSym, GateS.eval, gateRots, RotSym.eval, toN, angExp,
        PReg.offset, nexpr_eval]

/-- **`CX` needs exactly one side condition, and it is the ground theorem's own.**

`mk2` is `if c < t then [c,t] else [t,c]` and `RotSym.eval`'s `mergeSort` orders the same pair by
qubit, so the two canonicalisations agree whichever way distinct indices fall.

**They disagree at `c = t`, and that is not a gap — it is `opsOK`.**  On a self-loop `CX q q`,
`mk2` returns `[⟨q, X⟩, ⟨q, Z⟩]` (its `<` test is false, so it swaps) while `mergeSort` is stable
and keeps `[⟨q, Z⟩, ⟨q, X⟩]` — the same qubits with the kinds the other way round.  The verified
ground theorem `gateRots_denote_applyNat` carries `opsOK g = true`, which is exactly `c ≠ t`, so
this bridge inherits the precondition rather than inventing one.

And the degenerate case is not hypothetical — `gidneyAddMeasured 1` is on record emitting
`CX(2,2)`.  A caller that cannot discharge `c ≠ t` gets no theorem here, which is the correct
outcome: it also gets none from the ground dictionary. -/
theorem bridge_CX (env : VarEnv) (aenv : ArrEnv) (off : Nat) (c t : GExpr)
    (hne : c.eval env aenv ≠ t.eval env aenv) :
    symAt env aenv off (.CX c t) = gndAt env aenv off (.CX c t) := by
  by_cases h : off + c.eval env aenv < off + t.eval env aenv
  · simp [symAt, gndAt, gateRotsSym, cxRotsSym, GateS.eval, gateRots, cnotGate, mk2,
          RotSym.eval, toN, angExp, PReg.offset, nexpr_eval, h,
          mergeSort_pair ⟨off + c.eval env aenv, FormalRV.PPM.Prog.PKind.z⟩
            ⟨off + t.eval env aenv, FormalRV.PPM.Prog.PKind.x⟩ (Nat.le_of_lt h)]
  · have hlt : off + t.eval env aenv < off + c.eval env aenv := by omega
    simp [symAt, gndAt, gateRotsSym, cxRotsSym, GateS.eval, gateRots, cnotGate, mk2,
          RotSym.eval, toN, angExp, PReg.offset, nexpr_eval, h,
          mergeSort_pair_swap ⟨off + c.eval env aenv, FormalRV.PPM.Prog.PKind.z⟩
            ⟨off + t.eval env aenv, FormalRV.PPM.Prog.PKind.x⟩ (Nat.not_le.mpr hlt)]

/-! ## §2. The side condition is necessary

At `c = t` the two dictionaries differ, so `bridge_CX` needs the hypothesis `c ≠ t`. They name the
same qubits with the kinds exchanged. -/

/-- At `c = t` the bridge is false.  `mk2`'s `<` test fails and swaps to `[⟨q,X⟩, ⟨q,Z⟩ ]`;
`mergeSort` is stable and keeps `[⟨q,Z⟩, ⟨q,X⟩]`.  Same qubits, opposite kinds. -/
theorem bridge_CX_needs_distinct :
    symAt [] [] 0 (.CX (.lit 0) (.lit 0)) ≠ gndAt [] [] 0 (.CX (.lit 0) (.lit 0)) := by
  -- Not `decide`: the `Decidable` instance gets stuck on `mergeSort` under a `GExpr.eval`.
  --   And not `native_decide` — this repo does not admit it.
  simp [symAt, gndAt, gateRotsSym, cxRotsSym, GateS.eval, gateRots, cnotGate, mk2,
        RotSym.eval, toN, angExp, PReg.offset, nexpr_eval]

/-- …and it is satisfiable, so `bridge_CX` is not vacuous. -/
theorem bridge_CX_is_satisfiable :
    symAt [] [] 0 (.CX (.lit 0) (.lit 1)) = gndAt [] [] 0 (.CX (.lit 0) (.lit 1)) :=
  bridge_CX [] [] 0 (.lit 0) (.lit 1) (by decide)

/-! ## §3. `CCX`, by evaluation -/

/-- The two lists hold the same rotations, and wherever they differ both rotations have an all-`Z`
axis. -/
private def agreeUpToZ (a b : List RN) : Bool :=
  let allZ (r : RN) := r.axis.all (·.kind == .z)
  a.length == b.length && a.all (fun r => b.count r == a.count r) &&
    (a.zip b).all fun (x, y) => x == y || (allZ x && allZ y)

#guard [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)].all fun (a, b, c) =>
  let ccx : GateS := .CCX (.lit a) (.lit b) (.lit c)
  agreeUpToZ (symAt [] [] 0 ccx) (gndAt [] [] 0 ccx)

end FormalRV.QParamPPM.DictBridge
