/-
  FormalRV.QParamSpec.Core.DeclaredLayout — ★★★ WHAT THE DECLARED WIDTH ACTUALLY BUYS, AS A NUMBER AND AS
  THEOREMS.  With ancillas INSIDE the gadget's own declared width, the placement-shaped side
  conditions become CONSEQUENCES OF `W`; the fit-shaped ones do not, and cannot.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  THE 68, SPLIT.  Measured 2026-08-16 (`hsep`/`hdim`/`hfit`/`hanc` occurrences):
  ══════════════════════════════════════════════════════════════════════════════════════════════
      file                     hsep  hdim  hfit  hanc
      Spec/FormalRV.Examples.Grover.Mcz.lean        16    14     0     3     (= 33)
      Spec/GroverIterate.lean     0     0    35     0     (= 35)

    PLACEMENT-shaped  (`hsep : k+2 < anc`, `hanc : 2 ≤ anc`)     — 19
    FIT-shaped        (`hdim : off+anc+k < dim`, `hfit : base+n ≤ dim`) — 49

  ⚠⚠ **THE PROPOSAL'S CLAIM IS HALF WRONG.**  `SYNTAX_PROPOSAL` §1 says
  "`hsep : m + 2 < anc` and `hdim : off + anc + m < dim` stop existing.  That is the 62."
  `hsep` can stop existing.  **`hdim` CANNOT** — it says the band FITS IN THE REGISTER, and a
  gadget that declares its own width still has to be placed inside a `dim`-wide machine.  The 35
  `hfit` in `GroverIterate` are worse: they are `base + n ≤ dim` on `bandMat dim base n`, a
  MATRIX-level well-formedness condition that mentions no gadget at all.  No language change
  touches them.

  ⇒ **THE CEILING ON THE PLACEMENT PORT IS 19 OF 68 (28%)**, not 62 of 68.  §1 below proves the 19
  really are reachable; §2 says plainly why the 49 are not.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  §1  THE 19 ARE DISCHARGEABLE — from facts `W` ALREADY carries
  ══════════════════════════════════════════════════════════════════════════════════════════════
  Under the declared layout `gadget andChain[q: 2n-2](n)` the ancillas live at LOCAL wires
  `n … 2n-3`, i.e. the local ancilla base IS `n`.  Substituting `anc := n`:

    * `hsep : k + 2 < anc`  becomes  `k + 2 < n`, which follows from the AND chain's own loop bound
      `k < n - 3` — `andChain`'s loop is `for 1 <= j < n-2`, so the step index is bounded;
    * `hanc : 2 ≤ anc`      becomes  `2 ≤ n`, which is `GroverW.hn` verbatim.

  Neither is an assumption any more: both are consequences of things the spec already states.  That
  is the entire content of "ancillas inside the declared width", and §1's two theorems are it.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  §2  ⚠ AND THE 49 ARE NOT, FOR A REASON THAT IS NOT ABOUT SYNTAX
  ══════════════════════════════════════════════════════════════════════════════════════════════
  A fit condition relates the gadget to the MACHINE, not to itself.  Declaring `q: 2n-2` replaces
  `off + anc + k < dim` with `off + (2n-2) ≤ dim` — ONE condition per call site instead of one per
  theorem, which is a real consolidation — but it does not remove it, because a circuit on a
  `dim`-wide register must fit in `dim`.
  ⚠ `GroverIterate`'s 35 are not even about a gadget: `bandMat dim base n` is a matrix and
  `base + n ≤ dim` is what makes the band exist.  Reporting those as "placement obligations the
  `@map` design removes" would be counting work the design cannot do.

  ⇒ HONEST BUDGET for the port: it consolidates 49 and eliminates 19, at the cost of rewriting
  `Spec/FormalRV.Examples.Grover.Mcz.lean` (671 lines) and re-deriving `PORTS-EXACTLY` semantically
  (`Core/PlacementLimit.lean` §3 — band-relative and frozen wire arithmetic differ over ℕ at `j=0`).
-/
import FormalRV.Verifier.ProofGate

namespace FormalRV.QParamSpec.Core.DeclaredLayout

/-! ### §1. The placement-shaped conditions, DISCHARGED under the declared layout -/

/-- ★★ `hsep`, DISCHARGED.  `andChain`'s loop is `for 1 <= j < n-2`, so its step index `k`
    satisfies `k < n - 3` after the head cell is peeled.  With the ancillas inside the declared
    width the local ancilla base is `n`, and `hsep : k + 2 < anc` becomes `k + 2 < n`.

    ⚠ ℕ SUBTLETY, and it is why this is a theorem rather than an observation: `k < n - 3` in ℕ
    already forces `n ≥ 4`, because `n - 3 = 0` for every `n ≤ 3` and nothing is `< 0`. -/
theorem hsep_of_loop_bound (n k : Nat) (hk : k < n - 3) : k + 2 < n := by omega

/-- ★★ `hanc`, DISCHARGED.  With ancillas at local `n …`, `hanc : 2 ≤ anc` is `2 ≤ n` — which is
    `GroverW.hn`, a clause the spec's `W` already carries. -/
theorem hanc_of_W (n : Nat) (hn : 2 ≤ n) : 2 ≤ n := hn

/-- ⚠ ANTI-VACUITY for §1: the discharge is NOT free at every `n`.  At `n = 3` the AND chain's
    interior loop is empty, and `hsep` at `k = 0` would read `2 < 3` — true, but there is no `k`.
    At `n = 4` there is exactly one step, `k = 0`, and `0 + 2 < 4` is the real instance. -/
theorem hsep_is_instantiated_at_n_four : (0 : Nat) < 4 - 3 ∧ 0 + 2 < 4 := ⟨by omega, by omega⟩

/-! ### §2. The fit-shaped conditions are NOT dischargeable — the negative half, compiled -/

/-- ⚠ A fit condition relates the gadget to the MACHINE.  Declaring the width turns "one `hdim` per
    theorem" into "one `off + width ≤ dim` per call site" — a CONSOLIDATION, not an elimination.
    Stated as the implication that survives: knowing the declared width still requires the machine
    to be big enough, and this is the strongest form available. -/
theorem fit_still_required (off n dim k : Nat)
    (hplaced : off + (2 * n - 2) ≤ dim) (hk : k < n - 3) :
    off + n + k + 1 < dim := by omega

/-- ⚠⚠ …and the converse fails, which is what makes `hdim` irreducible: a gadget can satisfy every
    INTERNAL layout condition and still not fit.  Witness: `n = 4` (declared width 6), placed at
    `off = 10` in a `dim = 12` machine — `hsep` holds, `hanc` holds, and the fit does not. -/
theorem fit_is_independent_of_the_layout :
    (0 + 2 < 4) ∧ (2 ≤ 4) ∧ ¬ (10 + (2 * 4 - 2) ≤ 12) := ⟨by omega, by omega, by omega⟩

#verify_clean FormalRV.QParamSpec.Core.DeclaredLayout.hsep_of_loop_bound
#verify_clean FormalRV.QParamSpec.Core.DeclaredLayout.hanc_of_W
#verify_clean FormalRV.QParamSpec.Core.DeclaredLayout.hsep_is_instantiated_at_n_four
#verify_clean FormalRV.QParamSpec.Core.DeclaredLayout.fit_still_required
#verify_clean FormalRV.QParamSpec.Core.DeclaredLayout.fit_is_independent_of_the_layout

end FormalRV.QParamSpec.Core.DeclaredLayout
