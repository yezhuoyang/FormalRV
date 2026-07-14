/-
  FormalRV.Shor.CFS.CoherentResidueWellTyped — Milestone 1 of the coherent `|e⟩`-controlled residue
  bridge: the two `controlGate` prerequisites for the CFS in-place windowed multiplier
  `windowedModNMulInPlace`.

  ## Scope (semantic bridge = GAP 1; NOT the resource-faithful loop1 = GAP 2)

  These lemmas unblock the DIRECT controlled-modmult construction of the coherent residue stage: each
  exponent bit `k` will control one `windowedModNMulInPlace` multiply by `Mconst g N k % p_j`, so that
  the fold computes `residueFold`'s PSEUDO-residue `modexpProd g N M E % p_j` (= `residueFold_correct`'s
  value; NEVER the naïve `g^E mod p_j`).  `controlGate_applyNat` (`CoherentControl.lean:102`) needs the
  controlled gate to be well-typed AND to `Avoids` the flag/ancilla wires; these two lemmas provide
  exactly that for `windowedModNMulInPlace`.  This is a SEMANTIC-bridge step, NOT the paper's
  resource-faithful discrete-log loop1 (GAP 2); it makes no resource claim.

  ## Reuse, not reinvent

  Both lemmas are thin restatements/compositions of EXISTING machinery — no from-scratch re-proof:
    * `windowedModNMulInPlace_wellTyped` = `WindowedModNShor.windowedModNMulGate_wellTyped`
      (`windowedModNMulGate w bits N numWin a ainv` is def-eq to `windowedModNMulInPlace w bits a ainv
      N numWin`), so the private `windowedModNMulCircuit_wellTyped` + `accYSwap_cuccaro_wellTyped`
      already do the work.
    * the frame/avoids are `wellTyped_avoids` + `applyNat_avoids` (`CoherentControl.lean:36/48`) at
      `dim = footprint`.

  No `sorry`/`admit`/`native_decide`/new axioms.  New file; no existing decl modified.
-/
import FormalRV.Shor.CFS.CoherentControl
import FormalRV.Shor.WindowedModNShor

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.BQAlgo.WindowedModNShor

/-- The footprint (dimension) of the in-place mod-`N` windowed multiplier: every wire it touches lies
    strictly below `1 + 2w + (2·bits+1) + numWin·w + 1` (the comparison flag `…+numWin·w` inclusive).
    Matches `windowedModNMulGate_wellTyped`'s `hdim` bound and `residueFold`'s `residueWidth`. -/
def modNMulFootprint (w bits numWin : Nat) : Nat := 1 + 2 * w + (2 * bits + 1) + numWin * w + 1

/-- **Prereq 1 (REUSE): well-typedness of the CFS in-place windowed multiplier.**  A restatement of
    the existing `WindowedModNShor.windowedModNMulGate_wellTyped` for `windowedModNMulInPlace`'s own
    argument order — `windowedModNMulGate w bits N numWin a ainv` is DEF-EQ to
    `windowedModNMulInPlace w bits a ainv N numWin`, so no re-proof is done (the private
    `windowedModNMulCircuit_wellTyped` + `accYSwap_cuccaro_wellTyped` supply the content). -/
theorem windowedModNMulInPlace_wellTyped (w bits a ainv N numWin dim : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hdim : modNMulFootprint w bits numWin ≤ dim) :
    Gate.WellTyped dim (windowedModNMulInPlace w bits a ainv N numWin) :=
  windowedModNMulGate_wellTyped w bits N numWin a ainv dim hw hbits hdim

/-- **Prereq 2 (REUSE): the multiplier `Avoids` any wire at/above its footprint.**  From
    `wellTyped_avoids` at `dim = footprint`.  This is the `Avoids` that `controlGate_applyNat` consumes
    for the future `|e⟩`-flag and the shared control-ancilla, which are placed ABOVE the residue
    block. -/
theorem windowedModNMulInPlace_avoids (w bits a ainv N numWin p : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hp : modNMulFootprint w bits numWin ≤ p) :
    Avoids p (windowedModNMulInPlace w bits a ainv N numWin) :=
  wellTyped_avoids (modNMulFootprint w bits numWin) p hp
    (windowedModNMulInPlace w bits a ainv N numWin)
    (windowedModNMulInPlace_wellTyped w bits a ainv N numWin _ hw hbits (le_refl _))

/-- **Prereq 2′ (frame form the fold consumes): the multiplier FIXES every wire at/above its
    footprint.**  From `applyNat_avoids`.  So each `windowedModNMulInPlace` round leaves the
    `|e⟩`-register (the control flags) and the control-ancilla unchanged — the frame the coherent fold
    threads through every step. -/
theorem windowedModNMulInPlace_frame (w bits a ainv N numWin p : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hp : modNMulFootprint w bits numWin ≤ p)
    (f : Nat → Bool) :
    Gate.applyNat (windowedModNMulInPlace w bits a ainv N numWin) f p = f p :=
  applyNat_avoids p (windowedModNMulInPlace w bits a ainv N numWin) f
    (windowedModNMulInPlace_avoids w bits a ainv N numWin p hw hbits hp)

/-! ### Non-degenerate witnesses.

Real parameters: window `w = 2`, `numWin = 2`, `bits = 4` (`numWin·w = bits`), modulus `N = 9`,
multiplier `a = 2` invertible mod `9` (`2·5 = 10 ≡ 1`), footprint `= 1+4+9+4+1 = 19`, and a genuine
wire `25 > 19` strictly ABOVE the multiplier (the future flag/ancilla region). -/

example : Gate.WellTyped 20 (windowedModNMulInPlace 2 4 2 5 9 2) :=
  windowedModNMulInPlace_wellTyped 2 4 2 5 9 2 20 (by decide) (by decide) (by decide)

example : Avoids 25 (windowedModNMulInPlace 2 4 2 5 9 2) :=
  windowedModNMulInPlace_avoids 2 4 2 5 9 2 25 (by decide) (by decide) (by decide)

example (f : Nat → Bool) : Gate.applyNat (windowedModNMulInPlace 2 4 2 5 9 2) f 25 = f 25 :=
  windowedModNMulInPlace_frame 2 4 2 5 9 2 25 (by decide) (by decide) (by decide) f

#verify_clean windowedModNMulInPlace_wellTyped
#verify_clean windowedModNMulInPlace_avoids
#verify_clean windowedModNMulInPlace_frame

end FormalRV.CFS
