import FormalRV.PauliRotation.Syntax
import FormalRV.Resource.RotationCount

/-!
# Standard gate dictionary into the Pauli-rotation IR

This module defines the standard gates as rotation programs in the full-angle convention
`P_θ = exp(-iθP)`, each up to a stated global phase: `tGate`, `tDag`, `sGate`, `sDag`, `zGate`,
`xGate`, `yGate`, `hGate` (three π/4 rotations), `cnotGate` (π/4 rotations on `Z_c X_t`, `Z_c` and
`X_t`, built with `mk2`) and `cczGate`, the seven π/8 rotations of the CCZ phase polynomial, with
`cczLayer` placing them in one commuting layer. Well-formedness, T-counts and depths of these
programs are checked by `decide`. The module proves only these structural facts, not that each
program denotes its gate's matrix.

The dictionary follows Litinski's Table 1 (with `P_θ = exp(-iθP)` as above):

    T = Z_{π/8}    T† = Z_{−π/8}    S = Z_{π/4}    S† = Z_{−π/4}
    Z = Z_{π/2}    X = X_{π/2}      Y = Y_{π/2}
    H = Z_{π/4} · X_{π/4} · Z_{π/4}
    CNOT(c,t) = (Z_c X_t)_{π/4} · (Z_c)_{−π/4} · (X_t)_{−π/4}

`CCZ(a,b,c)` for `a < b < c` comes from the phase polynomial `4xyz = x + y + z − x⊕y − x⊕z − y⊕z + x⊕y⊕z`:
`+π/8` on each single `Z`, `−π/8` on each pair `ZZ` and `+π/8` on the triple `ZZZ`, so `countPi8 = 7` (cf.
`FormalRV/PPM/Rules/EightTToCCZScheme.lean`). The matrix rows and their global phases are proved elsewhere,
for example `hGate_denote` (phase `−i`), `cnot_rots_applyNat` (phase `e^{iπ/4}`) and `ccz_rots_denote`
(phase `e^{−iπ/8}`).
-/

namespace FormalRV.PauliRotation

open FormalRV.PPM.Prog

/-! ## §1. Single-qubit gates. -/

/-- One single-axis rotation as a one-layer program. -/
def rot1 (neg : Bool) (a : RAngle) (k : PKind) (q : Nat) : RotProg :=
  [[⟨neg, a, [⟨q, k⟩]⟩]]

def tGate (q : Nat) : RotProg := rot1 false .piEighth .z q
def tDag  (q : Nat) : RotProg := rot1 true  .piEighth .z q
def sGate (q : Nat) : RotProg := rot1 false .piQuarter .z q
def sDag  (q : Nat) : RotProg := rot1 true  .piQuarter .z q
def zGate (q : Nat) : RotProg := rot1 false .piHalf .z q
def xGate (q : Nat) : RotProg := rot1 false .piHalf .x q
def yGate (q : Nat) : RotProg := rot1 false .piHalf .y q

/-- `H = Z_{π/4} · X_{π/4} · Z_{π/4}` up to the global phase `−i` (`hGate_denote`). -/
def hGate (q : Nat) : RotProg :=
  rot1 false .piQuarter .z q ++ rot1 false .piQuarter .x q
    ++ rot1 false .piQuarter .z q

/-! ## §2. Two-qubit axes and CNOT. -/

/-- The sorted two-qubit product with kind `kc` on `c` and `kt` on `t`
(canonical whatever the index order; `c ≠ t` expected). -/
def mk2 (c : Nat) (kc : PKind) (t : Nat) (kt : PKind) : PauliProduct :=
  if c < t then [⟨c, kc⟩, ⟨t, kt⟩] else [⟨t, kt⟩, ⟨c, kc⟩]

/-- `CNOT(c,t) = (Z_c X_t)_{π/4} · (Z_c)_{−π/4} · (X_t)_{−π/4}` (up to the
global phase `e^{iπ/4}`).  Note the negative quarter rotations — this is why
the IR carries signs. -/
def cnotGate (c t : Nat) : RotProg :=
  [[⟨false, .piQuarter, mk2 c .z t .x⟩],
   [⟨true,  .piQuarter, [⟨c, .z⟩]⟩],
   [⟨true,  .piQuarter, [⟨t, .x⟩]⟩]]

/-! ## §3. CCZ: the seven π/8 rotations (T-count 7, no ancilla). -/

/-- `CCZ(a,b,c)` for `a < b < c`: `+π/8` on the three single `Z`s, `−π/8` on
the three pairs, `+π/8` on the triple.  Seven non-Clifford rotations and
nothing else — the rotation IR shows the Toffoli-class T-count directly. -/
def cczGate (a b c : Nat) : RotProg :=
  [[⟨false, .piEighth, [⟨a, .z⟩]⟩],
   [⟨false, .piEighth, [⟨b, .z⟩]⟩],
   [⟨false, .piEighth, [⟨c, .z⟩]⟩],
   [⟨true,  .piEighth, [⟨a, .z⟩, ⟨b, .z⟩]⟩],
   [⟨true,  .piEighth, [⟨a, .z⟩, ⟨c, .z⟩]⟩],
   [⟨true,  .piEighth, [⟨b, .z⟩, ⟨c, .z⟩]⟩],
   [⟨false, .piEighth, [⟨a, .z⟩, ⟨b, .z⟩, ⟨c, .z⟩]⟩]]

/-- All seven CCZ axes are Z-type, hence pairwise commuting: the whole CCZ
phase polynomial is one parallel layer.  This is the parallelism the layer
structure exists to express. -/
def cczLayer (a b c : Nat) : RotProg :=
  [[⟨false, .piEighth, [⟨a, .z⟩]⟩,
    ⟨false, .piEighth, [⟨b, .z⟩]⟩,
    ⟨false, .piEighth, [⟨c, .z⟩]⟩,
    ⟨true,  .piEighth, [⟨a, .z⟩, ⟨b, .z⟩]⟩,
    ⟨true,  .piEighth, [⟨a, .z⟩, ⟨c, .z⟩]⟩,
    ⟨true,  .piEighth, [⟨b, .z⟩, ⟨c, .z⟩]⟩,
    ⟨false, .piEighth, [⟨a, .z⟩, ⟨b, .z⟩, ⟨c, .z⟩]⟩]]

/-! ## §4. Structural anchors (`decide` on the concrete trees). -/

example : RotProg.wf (tGate 3) = true := by decide
example : RotProg.wf (hGate 0) = true := by decide
example : RotProg.wf (cnotGate 0 1) = true := by decide
example : RotProg.wf (cnotGate 5 2) = true := by decide  -- works either order
example : RotProg.wf (cczGate 0 1 2) = true := by decide
example : RotProg.wf (cczLayer 0 1 2) = true := by decide  -- One commuting layer

open FormalRV.Resource in
example : countPi8 (tGate 0) = 1 := by decide          -- T is one π/8
open FormalRV.Resource in
example : countPi8 (hGate 0) = 0 := by decide          -- H is Clifford-only
open FormalRV.Resource in
example : countPi8 (cnotGate 0 1) = 0 := by decide     -- CNOT is Clifford-only
open FormalRV.Resource in
example : countPi8 (cczGate 0 1 2) = 7 := by decide    -- the famous 7 T's
open FormalRV.Resource in
example : rotDepth (cczGate 0 1 2) = 7 := by decide       -- serialized: depth 7 …
open FormalRV.Resource in
example : rotDepth (cczLayer 0 1 2) = 1 := by decide      -- … grouped: depth 1
open FormalRV.Resource in
example : countPi8 (cczLayer 0 1 2) = 7 := by decide   -- same T-count

end FormalRV.PauliRotation
