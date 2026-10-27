import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail.Unloop3Step

/-!
# Gidney2025 resource proof: `gUnloop3`, the circuit half

The parse pins of `gUnloop3` and its halves, round and rounds (`gUnloop3HalfA_defines`, ...,
`gUnloop3_defines`); the ledger: the cubes, the two halves, the round and the tail (`u3CubeA`,
`u3Round`, `u3Total`); the double reflection, stated once at `g : Nat → Nat`
(`u3_double_reflect_A`, `u3_double_reflect_B`); the circuit half at four loop levels, with the fuel
floor computed from the parsed body at each (`gUnloop3HalfA_elab_cost`, `gUnloop3Round_elab_cost`,
`gUnloop3Rounds_elab_cost`, `gUnloop3_elab_cost`); and the ledger reductions, where the reflection
is spent on the `clifford` key (`u3Total_cliff_eq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-! ## §30 `gUnloop3` — THE TWENTY-SECOND COLUMN, AND THE FIRST WITH A **REFLECTED** Σ

**THE PRE-FLIGHT WAS RUN FIRST** (2026-08-26), and at TWO live points, not one:

    `--only gUnloop3 --pin W3a=3,W3b=2,ell=2,modulus=3,w3=2` → **AGREES**,
      `3 tried / 0 DISCARDED / 0 undecidable / 3 kept`;  toffoli 126 · t 882 · clifford 1844 ·
      rot 0 · meas 164.  Outer loop **1 trip**, so **4** `gUnloop3Step` bodies.
    `--only gUnloop3 --pin W3a=4,W3b=2,ell=2,modulus=3,w3=2` → **AGREES**, `3 / 0 / 0 / 3`;
      toffoli 250 · t 1750 · clifford 3592 · rot 0 · meas 320.  Outer loop **2 trips**, **8** step
      bodies.
    `--zerotables` at `W3a = 3`: clifford **1139**, i.e. the tables carry **705** of the 1844.

**THE DEGENERATE POINT IS `W3a = 2`, AND IT IS FORBIDDEN HERE.**  `gUnloop3Rounds` runs
`for 0 ≤ u2 < W3a - 2`, so at `W3a = 2` BOTH loop levels run zero trips and every number above
reduces to the ten-statement TAIL alone — the Σs are empty and the `Finset.sum_range_reflect` that
is the whole content of this column is never exercised.  A clearance read there was published once
and retracted.  Both points above have `W3a ≥ 3` on purpose, and
`gUnloop3_column_is_satisfiable` is stated at `W3a = 3`.

**THE ONE PIECE OF MATHEMATICS IS A DOUBLE `Finset.sum_range_reflect`, AND IT IS FORCED BY THE
ARTIFACT, NOT CHOSEN.**  `cliffU3`'s two Σs are written FORWARD, over `(u+2)` and `k`:

    Σ u < WA-2 . Σ k < WB . cliffU3Step(…, tOff + 2*((u+2)*(2*WB) + k     )*2^(2*wW))
    Σ u < WA-2 . Σ k < WB . cliffU3Step(…, tOff + 2*((u+2)*(2*WB) + WB + k)*2^(2*wW))

while the circuit — this is an UNcompute — runs BACKWARD, at `W3a-1-u2` and `W3b-1-k2`:

    gUnloop3HalfA trip (u2,k2):  tOff + 2*((W3a-1-u2)*(2*W3b) + W3b - 1 - k2      )*2^(2*w3)
    gUnloop3HalfB trip (u2,k2):  tOff + 2*((W3a-1-u2)*(2*W3b) + W3b + W3b - 1 - k2)*2^(2*w3)

Reflecting `u2 ↦ (W3a-2)-1-u2` sends `W3a-1-u2` to `u2+2`, and reflecting `k2 ↦ W3b-1-k2` sends
`W3b-1-k2` to `k2`.  `u3_double_reflect` below is exactly that, stated once at `g : Nat → Nat` and
spent on the ONE key that sees the table.  **No new induction**: `Finset.sum_range_reflect` is
Mathlib's, and the two `Finset.sum_congr`s that precede it discharge the ℕ-monus arithmetic under
the `u2 < W3a-2` / `k2 < W3b` the loop bounds already supply.

FIVE GADGETS, ONE COLUMN.  `gUnloop3HalfA`/`HalfB` (a `for` over `gUnloop3Step`, §29) →
`gUnloop3Round` (HalfA ⨾ ventCorrectAt ⨾ accYSwapG ⨾ HalfB) → `gUnloop3Rounds` (a `for` over
`gUnloop3Round`) → `gUnloop3` (Rounds ⨾ a TEN-statement tail).  Every leaf is already priced:
`gUnloop3Step_elab_cost` (§29), `ventCorrectAt_elab_cost`/`accYSwapG_elab_cost`/
`mzDescending_elab_cost`/`cxCascade_elab_cost` (§6/§23), `gPowerProduct_elab_cost`/
`gPowerProductRelease_elab_cost` (§20), `gParityGrid_cost` (§25).

FAITHFULNESS.  Gidney 2025 publishes Toffolis and qubits (`tbl:logical-costs`) and
`Additions|Lookups|Phaseups|Toffolis` (`tbl:subroutine-tallies`) — **there is no Clifford, T or
measurement column anywhere in the paper**.  So `clifford`, `t` and `meas` here are INTERNAL
CONSISTENCY — the elaborated circuit agrees with OUR OWN `resource` line — and are never a claim of
agreement with Gidney.  Only `toffoli` is a paper-facing key. -/

/-! ### §30a THE PARSE PINS — NOT HAND-TRANSCRIBED

`scripts/ProbeG25Unloop3.lean` `repr`-dumps the five parsed `GadgetDef`s; these are that dump with
`MapExpr.gen (GExpr.var "#i")` written as `MapExpr.idM`, and the `rfl`s are what check them back.

THE LONG RECORD-SLOT EXPRESSIONS ARE `∃`-ABSTRACTED, exactly as in §23b, and for the same
reason: `Circ.costN?` prices by CONSTRUCTOR and never by slot, so a record-band argument cannot
move any number below.  What is NOT abstracted is every argument that CAN move one — `w3`, `ell`,
`modulus`, the loop bounds, and above all the TABLE CUBE, which is written out in full. -/

theorem gUnloop3HalfA_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3HalfA" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "u2", "tOff", "recBase", "cb"]
      ∧ ∃ jE kE roE cbE : GExpr, d.body =
          Circ.forRange "k2" (.lit 0) (.var "W3b")
            (Circ.call "gUnloop3Step"
              [.var "w3", .var "ell", .var "modulus", .var "dlogBase", .var "resBase",
               .var "addrBase", .var "ppBase", .var "helpBase", jE, kE,
               GExpr.add (.var "tOff")
                 (GExpr.mul
                   (GExpr.mul (.lit 2)
                     (GExpr.sub
                       (GExpr.sub
                         (GExpr.add
                           (GExpr.mul
                             (GExpr.sub (GExpr.sub (.var "W3a") (.lit 1)) (.var "u2"))
                             (GExpr.mul (.lit 2) (.var "W3b")))
                           (.var "W3b"))
                         (.lit 1))
                       (.var "k2")))
                   (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3")))),
               roE, cbE] MapExpr.idM) :=
  ⟨_, rfl, rfl, _, _, _, _, rfl⟩

/-- `HalfB`'s CUBE HAS ONE MORE `+ W3b` THAN `HalfA`'s, AND THAT IS THE WHOLE DIFFERENCE IN
    PRICE.  It also carries a `ventA` parameter that this column never reads — see the artifact's
    own note at `Gidney2025.prog:1063`: the third vent contributor is in ANOTHER unit's band and
    is UNSTATABLE, so `ventA` is dead here by design, not by omission. -/
theorem gUnloop3HalfB_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3HalfB" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "u2", "tOff", "ventA", "recBase", "cb"]
      ∧ ∃ jE kE roE cbE : GExpr, d.body =
          Circ.forRange "k2" (.lit 0) (.var "W3b")
            (Circ.call "gUnloop3Step"
              [.var "w3", .var "ell", .var "modulus", .var "dlogBase", .var "resBase",
               .var "addrBase", .var "ppBase", .var "helpBase", jE, kE,
               GExpr.add (.var "tOff")
                 (GExpr.mul
                   (GExpr.mul (.lit 2)
                     (GExpr.sub
                       (GExpr.sub
                         (GExpr.add
                           (GExpr.add
                             (GExpr.mul
                               (GExpr.sub (GExpr.sub (.var "W3a") (.lit 1)) (.var "u2"))
                               (GExpr.mul (.lit 2) (.var "W3b")))
                             (.var "W3b"))
                           (.var "W3b"))
                         (.lit 1))
                       (.var "k2")))
                   (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3")))),
               roE, cbE] MapExpr.idM) :=
  ⟨_, rfl, rfl, _, _, _, _, rfl⟩

theorem gUnloop3Round_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3Round" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "u2", "tOff", "ventA", "recBase", "cb"]
      ∧ ∃ vcE cbBE : GExpr, d.body =
          Circ.seq
            (Circ.call "gUnloop3HalfA"
              [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "dlogBase",
               .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "u2",
               .var "tOff", .var "recBase", .var "cb"] MapExpr.idM)
            (Circ.seq
              (Circ.call "ventCorrectAt"
                [vcE, .lit 1, GExpr.add (.var "ell") (.lit 1),
                 GExpr.add (.var "helpBase") (.lit 1), .lit 3] MapExpr.idM)
              (Circ.seq
                (Circ.call "accYSwapG"
                  [GExpr.add (.var "ell") (.lit 1), GExpr.add (.var "resBase") (.lit 1), .lit 3,
                   GExpr.add (.var "helpBase") (.lit 1), .lit 3] MapExpr.idM)
                (Circ.call "gUnloop3HalfB"
                  [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "dlogBase",
                   .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "u2",
                   .var "tOff", .var "ventA", .var "recBase", cbBE] MapExpr.idM))) :=
  ⟨_, rfl, rfl, _, _, rfl⟩

theorem gUnloop3Rounds_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3Rounds" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "tOff", "ventA", "recBase", "cb"]
      ∧ ∃ cbE : GExpr, d.body =
          Circ.forRange "u2" (.lit 0) (GExpr.sub (.var "W3a") (.lit 2))
            (Circ.call "gUnloop3Round"
              [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "dlogBase",
               .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "u2",
               .var "tOff", .var "ventA", .var "recBase", cbE] MapExpr.idM) :=
  ⟨_, rfl, rfl, _, rfl⟩

/-! ### §30b THE LEDGER — the cubes, the two halves, the round, and the tail

`sumCost` IS RAIL MATERIAL, NOT A DEFINITION FOR THIS COLUMN.  It is EXACTLY the vector
`cost_call_forRange_sum_bdd` and `cost_forRange_sum_bdd` already conclude with, named so that four
loop levels below can be stated in one line each instead of five. -/

def sumCost (n : Nat) (x : Nat → Cost) : Cost :=
  { t     := ∑ k ∈ Finset.range n, (x k).t
  , toff  := ∑ k ∈ Finset.range n, (x k).toff
  , cliff := ∑ k ∈ Finset.range n, (x k).cliff
  , rot   := ∑ k ∈ Finset.range n, (x k).rot
  , meas  := ∑ k ∈ Finset.range n, (x k).meas }

/-- the table cube `gUnloop3HalfA` hands `gUnloop3Step` at outer trip `u2`, inner trip `k2`.
    WRITTEN IN THE CIRCUIT'S OWN, DESCENDING INDEXING — `W3a-1-u2`, `W3b-1-k2`.  Putting the
    reflection in here would hide the very thing this column has to prove. -/
def u3CubeA (w3 W3a W3b tv u2 k2 : Nat) : Nat :=
  tv + 2 * ((W3a - 1 - u2) * (2 * W3b) + W3b - 1 - k2) * 2 ^ (2 * w3)

def u3CubeB (w3 W3a W3b tv u2 k2 : Nat) : Nat :=
  tv + 2 * ((W3a - 1 - u2) * (2 * W3b) + W3b + W3b - 1 - k2) * 2 ^ (2 * w3)

def u3TripA (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat) (u2 k2 : Nat) : Cost :=
  u3StepCost w3 e md (u3CubeA w3 W3a W3b tv u2 k2) tanf tbar

def u3TripB (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat) (u2 k2 : Nat) : Cost :=
  u3StepCost w3 e md (u3CubeB w3 W3a W3b tv u2 k2) tanf tbar

/-- ONE ROUND: `W3b` `HalfA` steps, `ventCorrectAt(ell+1)` = `e+2` Cliffords,
    `accYSwapG(ell+1)` = `3·(e+2)` Cliffords, then `W3b` `HalfB` steps.  The `4·(ell+1)` of
    `cliffU3`'s `(WA-2)*4*(ellW+1)` is those two middle statements and nothing else.

THE TWO MIDDLE STATEMENTS ARE SUMMED **HERE**, AS `4*(e+2)`, AND THAT IS A TACTIC DECISION WITH
A MEASURED CAUSE.  Written as `+ (e+2) + 3*(e+2)`, `Finset.sum_const` produces TWO products
`(W3a-2)*(e+2)` and `(W3a-2)*(3*(e+2))` that have to be recombined into `cliffU3`'s
`(WA-2)*4*(ellW+1)` — and `omega` atomises the second one WITHOUT distributing while distributing
the first, so the recombination is not available to it and the supplied `ring` equation does not
close the gap.  MEASURED: the failure report lists `↑(W3a-2) * ↑(3*(e+2))` and `↑(W3a-2) * ↑e`
as unrelated atoms.  Summing at the round removes the nonlinearity instead of arguing with it. -/
def u3Round (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat) (u2 : Nat) : Cost :=
  { t     := (sumCost W3b (u3TripA w3 W3a W3b e md tv tanf tbar u2)).t
             + (sumCost W3b (u3TripB w3 W3a W3b e md tv tanf tbar u2)).t
  , toff  := (sumCost W3b (u3TripA w3 W3a W3b e md tv tanf tbar u2)).toff
             + (sumCost W3b (u3TripB w3 W3a W3b e md tv tanf tbar u2)).toff
  , cliff := (sumCost W3b (u3TripA w3 W3a W3b e md tv tanf tbar u2)).cliff
             + 4 * (e + 2)
             + (sumCost W3b (u3TripB w3 W3a W3b e md tv tanf tbar u2)).cliff
  , rot   := (sumCost W3b (u3TripA w3 W3a W3b e md tv tanf tbar u2)).rot
             + (sumCost W3b (u3TripB w3 W3a W3b e md tv tanf tbar u2)).rot
  , meas  := (sumCost W3b (u3TripA w3 W3a W3b e md tv tanf tbar u2)).meas
             + (sumCost W3b (u3TripB w3 W3a W3b e md tv tanf tbar u2)).meas }

/-- **THE WHOLE `gUnloop3`.**  `Rounds` plus the ten-statement tail, written summand by summand
    in the tail's own execution order so that a reader can put each term against a line of
    `Gidney2025.prog:1108-1156`:

      `mzDescending(ell+1)`      `e+2` cliff, `e+2` meas
      the INLINED `mxDescending` `2·(e+2)` cliff, `e+2` meas
      `cxCascade(2·w3)`          `2·w3` cliff
      `powerProduct(w3)` ×2      `2^w3 − w3 − 1` toff and `2^w3` cliff each
      the parity grid            `3·2^w3·2^w3` cliff
      `powerProductRelease(w3)`×2 `2^w3 − w3 − 1` meas each
      `cxCascade(2·w3)`          `2·w3` cliff -/
def u3Total (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat) : Cost :=
  -- THE `t` KEY READS THE TAIL TOO.  Writing `t := Rounds.t` alone was my first version and it
  -- is FALSE: the two tail `powerProduct`s carry `2·7·(2^w3 − w3 − 1)` T, which is `7·toffVent(2·w3)`
  -- — precisely the `7 *` of the spec's `t: 7*toffU3(…)` applied to `toffU3`'s tail summand.  The
  -- `toffoli` key would have been right and the `t` key wrong by exactly a factor on one summand.
  { t     := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).t
             + 2 * (ppCost w3).t
  , toff  := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).toff
             + 2 * (ppCost w3).toff
  , cliff := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).cliff
             + (e + 2) + 2 * (e + 2) + 2 * w3
             + 2 * (ppCost w3).cliff + 3 * (2 ^ w3 * 2 ^ w3)
             + 2 * (ppRelCost w3).cliff + 2 * w3
  , rot   := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).rot
  , meas  := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).meas
             + (e + 2) + (e + 2) + 2 * (ppRelCost w3).meas }

/-! ### §30c THE DOUBLE REFLECTION — stated once, at `g : Nat → Nat`

THIS IS THE ONLY MATHEMATICS IN §30, and it is four lines of Mathlib.  It is stated at a bare
`g : Nat → Nat` rather than at `Cost` because FOUR of the five keys do not read the cube at all
(their Σs collapse to products by `Finset.sum_const`), and the fifth — `clifford` — is the only
place a reflection can be needed.  Stating it at `Cost` would suggest all five keys depend on the
table; they do not, and §30f checks that they do not.

THE TWO `Finset.sum_congr`s ARE NOT BOOKKEEPING.  `(W3a-1-u2)` and `(W3b-1-k2)` are ℕ MONUS, and
the identities `W3a-1-((W3a-2)-1-u2) = u2+2` and `A + W3b - 1 - (W3b-1-k2) = A + k2` are FALSE
without the bounds — at `u2 ≥ W3a-2` the first clamps.  The bounds come from the `Finset.range`
membership, which is why the congr has to happen INSIDE the sum and cannot be a rewrite. -/
theorem u3_reflect_inner (W3b A : Nat) (hWb : 1 ≤ W3b) (g : Nat → Nat) :
    ∑ k2 ∈ Finset.range W3b, g (A + W3b - 1 - k2)
      = ∑ k ∈ Finset.range W3b, g (A + k) := by
  rw [← Finset.sum_range_reflect (fun k => g (A + k)) W3b]
  refine Finset.sum_congr rfl (fun k2 hk2 => ?_)
  rw [Finset.mem_range] at hk2
  congr 1
  omega

theorem u3_reflect_outer (W3a : Nat) (hWa : 2 ≤ W3a) (g : Nat → Nat) :
    ∑ u2 ∈ Finset.range (W3a - 2), g (W3a - 1 - u2)
      = ∑ u ∈ Finset.range (W3a - 2), g (u + 2) := by
  rw [← Finset.sum_range_reflect (fun u => g (u + 2)) (W3a - 2)]
  refine Finset.sum_congr rfl (fun u2 hu2 => ?_)
  rw [Finset.mem_range] at hu2
  congr 1
  omega

/-- **THE `HalfA` DOUBLE Σ, REFLECTED ONTO THE SPEC'S FORWARD INDEXING.**  THE OUTER
    REFLECTION HAS TO HAPPEN AFTER THE INNER ONE, because the inner one is what removes `k2` from
    the cube and leaves a function of `W3a-1-u2` ALONE for the outer `sum_range_reflect` to see. -/
theorem u3_double_reflect_A (w3 W3a W3b tv : Nat) (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b)
    (g : Nat → Nat) :
    ∑ u2 ∈ Finset.range (W3a - 2), ∑ k2 ∈ Finset.range W3b,
        g (u3CubeA w3 W3a W3b tv u2 k2)
      = ∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
          g (tv + 2 * ((u + 2) * (2 * W3b) + k) * 2 ^ (2 * w3)) := by
  have hin : ∀ u2 : Nat, ∑ k2 ∈ Finset.range W3b, g (u3CubeA w3 W3a W3b tv u2 k2)
      = ∑ k ∈ Finset.range W3b,
          g (tv + 2 * ((W3a - 1 - u2) * (2 * W3b) + k) * 2 ^ (2 * w3)) := by
    intro u2
    exact u3_reflect_inner W3b ((W3a - 1 - u2) * (2 * W3b)) hWb
      (fun m => g (tv + 2 * m * 2 ^ (2 * w3)))
  simp only [hin]
  exact u3_reflect_outer W3a hWa
    (fun a => ∑ k ∈ Finset.range W3b, g (tv + 2 * (a * (2 * W3b) + k) * 2 ^ (2 * w3)))

/-- **THE `HalfB` DOUBLE Σ.**  THE INNER `A` IS `(W3a-1-u2)*(2*W3b) + W3b`, NOT
    `(W3a-1-u2)*(2*W3b)` — the extra `+ W3b` is the second half of the round, and reading it as
    part of `k2`'s reflection instead of part of `A` is exactly the off-by-`W3b` that would make
    `HalfB` price at `HalfA`'s cubes and still be a true-looking equation on the four keys that do
    not read the table. -/
theorem u3_double_reflect_B (w3 W3a W3b tv : Nat) (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b)
    (g : Nat → Nat) :
    ∑ u2 ∈ Finset.range (W3a - 2), ∑ k2 ∈ Finset.range W3b,
        g (u3CubeB w3 W3a W3b tv u2 k2)
      = ∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
          g (tv + 2 * ((u + 2) * (2 * W3b) + W3b + k) * 2 ^ (2 * w3)) := by
  have hin : ∀ u2 : Nat, ∑ k2 ∈ Finset.range W3b, g (u3CubeB w3 W3a W3b tv u2 k2)
      = ∑ k ∈ Finset.range W3b,
          g (tv + 2 * ((W3a - 1 - u2) * (2 * W3b) + W3b + k) * 2 ^ (2 * w3)) := by
    intro u2
    exact u3_reflect_inner W3b ((W3a - 1 - u2) * (2 * W3b) + W3b) hWb
      (fun m => g (tv + 2 * m * 2 ^ (2 * w3)))
  simp only [hin]
  exact u3_reflect_outer W3a hWa
    (fun a => ∑ k ∈ Finset.range W3b,
      g (tv + 2 * (a * (2 * W3b) + W3b + k) * 2 ^ (2 * w3)))


/-! ### §30d THE CIRCUIT HALF — FOUR LOOP LEVELS, AND A FUEL FLOOR COMPUTED AT EACH

**THE FUEL FLOOR IS COMPUTED FROM THE PARSED BODY AT EVERY LEVEL, NOT GUESSED AND NOT AN
UP-SET.**  Writing `F₀` for the fuel AT the call, `elab_call_idM` puts the body at `F₀−1`, and an
`n`-statement right-nested `⨾` spine puts statement `i` at `F₀−2−i` (the last two share `F₀−1−n`).
`cost_call_forRange_sum_bdd` concludes at `F+2` with its cell at `F`.  Level by level:

  `gUnloop3HalfA`/`HalfB`  cell = `gUnloop3Step` (+37, §29) ⇒ **+39**.
  `gUnloop3Round`          FOUR statements: `HalfA`(+39) at `F₀−2`, `ventCorrectAt`(+5) at `F₀−3`,
                           `accYSwapG`(+6) at `F₀−4`, `HalfB`(+39) at `F₀−4`.  The BINDING demand
                           is the LAST statement, `F₀−4 ≥ 39` ⇒ **+43** — not the first, which
                           only needs `41`.
  `gUnloop3Rounds`         cell = `gUnloop3Round` (+43) ⇒ **+45**.
  `gUnloop3`               TEN statements: `Rounds`(+45) at `F₀−2` ⇒ `F₀ ≥ 47`; every other demand
                           is smaller (the next largest is `powerProductRelease`(+13) at `F₀−10`,
                           i.e. `F₀ ≥ 23`) ⇒ **+47**.

THE PRE-FLIGHT INDEPENDENTLY REPORTS `fuel 48, GROUND, fuel-stable` at both live points.  That
is a MEASUREMENT of the same floor by another program, and it agrees. -/

/-- THE INLINED `mxDescending`, AS A BAND.  IT IS INLINED IN THE ARTIFACT AND THE ARTIFACT
    SAYS WHY (`Gidney2025.prog:1126-1132`): the vent loop further down reads THIS band, and the
    checker credits a read only against a `measure` in the SAME unit.  `Circ.costN?` prices by
    CONSTRUCTOR, so the inlined band costs exactly what the CALL costs — `mxDescCost` — and this
    theorem is that sentence rather than a remark. -/
theorem cost_mx_band {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE qE sE cE : GExpr) (nv : Nat) (hWE : WE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 5) eenv
        (Circ.forRange "b" (.lit 0) WE
          (Circ.seq (Circ.H qE)
            (Circ.seq (Circ.measure qE sE) (Circ.cif cE (Circ.X qE)))))).costN? 0 lenv aenv
      = some (mxDescCost nv) := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 4) eenv "b" (.lit 0) WE _
    (fun _ => ({ cliff := 2, meas := 1 } : Cost)) nv (by simpa using hWE) ?_) ?_
  · intro k _
    rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl]
    simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    rfl
  · simp only [Option.some_inj, mxDescCost, Cost.mk.injEq, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    and_intros <;> first | omega | trivial

set_option maxHeartbeats 1000000 in
/-- `gUnloop3HalfA` — `W3b` trips of `gUnloop3Step`, the cube DESCENDING in `k2`.
    STATED AT ARBITRARY ARGUMENT `GExpr`s, because this lemma is spent UNDER the `u2` binder of
    `gUnloop3Rounds` (through `gUnloop3Round`), where `u2` is `.var "u2"` and not a literal. -/
theorem gUnloop3HalfA_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WaE WbE elE mdE dbE rbE adE pbE hbE u2E tE roE cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv u2v : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (hWaE : WaE.eval eenv aenv = W3av)
    (hWbE : WbE.eval eenv aenv = W3bv) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv)
    (hu2E : u2E.eval eenv aenv = u2v) (hw : 1 ≤ w3v) (hf : 5 ≤ f) :
    (elabAt gGadgets aenv (f + 39) eenv
        (Circ.call "gUnloop3HalfA"
          [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, roE, cbE] mm)).costN?
            0 lenv aenv
      = some (sumCost W3bv (u3TripA w3v W3av W3bv e mdv tv tanf tbar u2v)) := by
  obtain ⟨d, hfind, hparams, jE, kE, roE', cbE', hbody⟩ := gUnloop3HalfA_defines
  rw [show f + 39 = f + 38 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 38) eenv hfind
        [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, roE, cbE] hm,
      hparams, hbody]
  refine Eq.trans (cost_forRange_sum_bdd eenv lenv (f + 37) "k2" _ _ _
    (u3TripA w3v W3av W3bv e mdv tv tanf tbar u2v) W3bv (by simpa using hWbE) ?_) rfl
  intro k2 _
  refine gUnloop3Step_elab_cost (("k2", (0 : Nat) + k2) :: eenv) lenv f
    _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
    w3v e mdv (u3CubeA w3v W3av W3bv tv u2v k2) tanf tbar hanf hbar
    (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v; simpa using hwE)
    (by show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1; simpa using helE)
    (by show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv; simpa using hmdE)
    ?_ hw hf
  show (GExpr.add (.lit (tE.eval eenv aenv))
      (GExpr.mul
        (GExpr.mul (.lit 2)
          (GExpr.sub
            (GExpr.sub
              (GExpr.add
                (GExpr.mul
                  (GExpr.sub (GExpr.sub (.lit (WaE.eval eenv aenv)) (.lit 1))
                    (.lit (u2E.eval eenv aenv)))
                  (GExpr.mul (.lit 2) (.lit (WbE.eval eenv aenv))))
                (.lit (WbE.eval eenv aenv)))
              (.lit 1))
            (.var "k2")))
        (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv)))))).eval
      (("k2", (0 : Nat) + k2) :: eenv) aenv
    = u3CubeA w3v W3av W3bv tv u2v k2
  simp only [nexpr_eval, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
    hwE, hWaE, hWbE, htE, hu2E, u3CubeA, Nat.zero_add]

set_option maxHeartbeats 1000000 in
/-- `gUnloop3HalfB` — identical to `HalfA` but for the extra `+ W3b` in the cube, which is what
    puts the second half of each round on the second `W3b` block of cubes. -/
theorem gUnloop3HalfB_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WaE WbE elE mdE dbE rbE adE pbE hbE u2E tE vaE roE cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv u2v : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (hWaE : WaE.eval eenv aenv = W3av)
    (hWbE : WbE.eval eenv aenv = W3bv) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv)
    (hu2E : u2E.eval eenv aenv = u2v) (hw : 1 ≤ w3v) (hf : 5 ≤ f) :
    (elabAt gGadgets aenv (f + 39) eenv
        (Circ.call "gUnloop3HalfB"
          [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, vaE, roE, cbE] mm)).costN?
            0 lenv aenv
      = some (sumCost W3bv (u3TripB w3v W3av W3bv e mdv tv tanf tbar u2v)) := by
  obtain ⟨d, hfind, hparams, jE, kE, roE', cbE', hbody⟩ := gUnloop3HalfB_defines
  rw [show f + 39 = f + 38 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 38) eenv hfind
        [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, vaE, roE, cbE] hm,
      hparams, hbody]
  refine Eq.trans (cost_forRange_sum_bdd eenv lenv (f + 37) "k2" _ _ _
    (u3TripB w3v W3av W3bv e mdv tv tanf tbar u2v) W3bv (by simpa using hWbE) ?_) rfl
  intro k2 _
  refine gUnloop3Step_elab_cost (("k2", (0 : Nat) + k2) :: eenv) lenv f
    _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
    w3v e mdv (u3CubeB w3v W3av W3bv tv u2v k2) tanf tbar hanf hbar
    (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v; simpa using hwE)
    (by show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1; simpa using helE)
    (by show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv; simpa using hmdE)
    ?_ hw hf
  show (GExpr.add (.lit (tE.eval eenv aenv))
      (GExpr.mul
        (GExpr.mul (.lit 2)
          (GExpr.sub
            (GExpr.sub
              (GExpr.add
                (GExpr.add
                  (GExpr.mul
                    (GExpr.sub (GExpr.sub (.lit (WaE.eval eenv aenv)) (.lit 1))
                      (.lit (u2E.eval eenv aenv)))
                    (GExpr.mul (.lit 2) (.lit (WbE.eval eenv aenv))))
                  (.lit (WbE.eval eenv aenv)))
                (.lit (WbE.eval eenv aenv)))
              (.lit 1))
            (.var "k2")))
        (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv)))))).eval
      (("k2", (0 : Nat) + k2) :: eenv) aenv
    = u3CubeB w3v W3av W3bv tv u2v k2
  simp only [nexpr_eval, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
    hwE, hWaE, hWbE, htE, hu2E, u3CubeB, Nat.zero_add]

set_option maxHeartbeats 1000000 in
/-- ONE ROUND.  THE `ventCorrectAt` AND THE `accYSwapG` BETWEEN THE TWO HALVES ARE THE ONLY
    THING IN THIS COLUMN THAT IS NOT A STEP, and together they are `(e+2) + 3·(e+2) = 4·(ell+1)`
    Cliffords — which is `cliffU3`'s `(WA-2)*4*(ellW+1)` divided by the trip count.  Neither
    touches a table, so neither appears in any other key. -/
theorem gUnloop3Round_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WaE WbE elE mdE dbE rbE adE pbE hbE u2E tE vaE roE cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv u2v : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (hWaE : WaE.eval eenv aenv = W3av)
    (hWbE : WbE.eval eenv aenv = W3bv) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv)
    (hu2E : u2E.eval eenv aenv = u2v) (hw : 1 ≤ w3v) (hf : 5 ≤ f) :
    (elabAt gGadgets aenv (f + 43) eenv
        (Circ.call "gUnloop3Round"
          [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, vaE, roE, cbE] mm)).costN?
            0 lenv aenv
      = some (u3Round w3v W3av W3bv e mdv tv tanf tbar u2v) := by
  obtain ⟨d, hfind, hparams, vcE, cbBE, hbody⟩ := gUnloop3Round_defines
  rw [show f + 43 = f + 42 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 42) eenv hfind
        [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, vaE, roE, cbE] hm,
      hparams, hbody,
      show f + 42 = f + 39 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gUnloop3HalfA_elab_cost eenv lenv (f + 2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w3v W3av W3bv e mdv tv u2v tanf tbar hanf hbar
      (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v; simpa using hwE)
      (by show (GExpr.lit (WaE.eval eenv aenv)).eval _ aenv = W3av; simpa using hWaE)
      (by show (GExpr.lit (WbE.eval eenv aenv)).eval _ aenv = W3bv; simpa using hWbE)
      (by show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1; simpa using helE)
      (by show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv; simpa using hmdE)
      (by show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv; simpa using htE)
      (by show (GExpr.lit (u2E.eval eenv aenv)).eval _ aenv = u2v; simpa using hu2E) hw (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (ventCorrectAt_elab_cost eenv lenv (f + 36) _ _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (accYSwapG_elab_cost eenv lenv (f + 34) _ _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
    (gUnloop3HalfB_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w3v W3av W3bv e mdv tv u2v tanf tbar hanf hbar
      (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v; simpa using hwE)
      (by show (GExpr.lit (WaE.eval eenv aenv)).eval _ aenv = W3av; simpa using hWaE)
      (by show (GExpr.lit (WbE.eval eenv aenv)).eval _ aenv = W3bv; simpa using hWbE)
      (by show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1; simpa using helE)
      (by show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv; simpa using hmdE)
      (by show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv; simpa using htE)
      (by show (GExpr.lit (u2E.eval eenv aenv)).eval _ aenv = u2v; simpa using hu2E) hw hf)))) ?_
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, helE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, helE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, u3Round,
      ventCorrectCost, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

set_option maxHeartbeats 1000000 in
/-- `gUnloop3Rounds` — `W3a − 2` rounds.  AT `W3a = 2` THIS IS THE EMPTY SUM, which is exactly
    why the anti-vacuity witness below is at `W3a = 3` and the header forbids measuring here. -/
theorem gUnloop3Rounds_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WaE WbE elE mdE dbE rbE adE pbE hbE tE vaE roE cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (hWaE : WaE.eval eenv aenv = W3av)
    (hWbE : WbE.eval eenv aenv = W3bv) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv) (hw : 1 ≤ w3v) (hf : 5 ≤ f) :
    (elabAt gGadgets aenv (f + 45) eenv
        (Circ.call "gUnloop3Rounds"
          [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, tE, vaE, roE, cbE] mm)).costN?
            0 lenv aenv
      = some (sumCost (W3av - 2) (u3Round w3v W3av W3bv e mdv tv tanf tbar)) := by
  obtain ⟨d, hfind, hparams, cbE', hbody⟩ := gUnloop3Rounds_defines
  rw [show f + 45 = f + 44 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 44) eenv hfind
        [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, tE, vaE, roE, cbE] hm,
      hparams, hbody]
  refine Eq.trans (cost_forRange_sum_bdd eenv lenv (f + 43) "u2" _ _ _
    (u3Round w3v W3av W3bv e mdv tv tanf tbar) (W3av - 2) ?_ ?_) rfl
  · show (GExpr.sub (.lit (WaE.eval eenv aenv)) (.lit 2)).eval eenv aenv - (0 : Nat) = W3av - 2
    simp only [nexpr_eval, hWaE, Nat.sub_zero]
  · intro u2 _
    exact gUnloop3Round_elab_cost (("u2", (0 : Nat) + u2) :: eenv) lenv f
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w3v W3av W3bv e mdv tv u2 tanf tbar hanf hbar
      (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v; simpa using hwE)
      (by show (GExpr.lit (WaE.eval eenv aenv)).eval _ aenv = W3av; simpa using hWaE)
      (by show (GExpr.lit (WbE.eval eenv aenv)).eval _ aenv = W3bv; simpa using hWbE)
      (by show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1; simpa using helE)
      (by show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv; simpa using hmdE)
      (by show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv; simpa using htE)
      (by show (GExpr.var "u2").eval (("u2", (0 : Nat) + u2) :: eenv) aenv = u2
          simp only [nexpr_eval, List.find?_cons, beq_self_eq_true, Option.map_some,
            Option.getD_some, Nat.zero_add])
      hw hf


/-! ### §30e `gUnloop3` ITSELF — `Rounds` AND A TEN-STATEMENT TAIL -/

theorem gUnloop3_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "tOff", "ventC", "ventA", "recBase", "cb"]
      ∧ ∃ (mzE qE sE cE vcE r1E r2E : GExpr) (vq : GPred), d.body =
          Circ.seq
            (Circ.call "gUnloop3Rounds"
              [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "dlogBase",
               .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "tOff",
               .var "ventA", .var "recBase", .var "cb"] MapExpr.idM)
          (Circ.seq
            (Circ.call "mzDescending"
              [GExpr.add (.var "ell") (.lit 1), GExpr.add (.var "helpBase") (.lit 1), .lit 3, mzE]
              MapExpr.idM)
          (Circ.seq
            (Circ.forRange "b" (.lit 0) (GExpr.add (.var "ell") (.lit 1))
              (Circ.seq (Circ.H qE) (Circ.seq (Circ.measure qE sE) (Circ.cif cE (Circ.X qE)))))
          (Circ.seq
            (Circ.call "cxCascade"
              [GExpr.mul (.lit 2) (.var "w3"), .lit 3, GExpr.add (.var "dlogBase") (.lit 1),
               .lit 1, .var "addrBase"] MapExpr.idM)
          (Circ.seq
            (Circ.call "powerProduct" [.var "w3", .var "addrBase", .var "ppBase"] MapExpr.idM)
          (Circ.seq
            (Circ.call "powerProduct"
              [.var "w3", GExpr.add (.var "addrBase") (.var "w3"),
               GExpr.add (.var "ppBase") (GExpr.pow (.lit 2) (.var "w3"))] MapExpr.idM)
          (Circ.seq
            (Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.var "w3"))
              (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.var "w3"))
                (Circ.cifPar "i" (GExpr.add (.var "ell") (.lit 1)) vcE vq
                  (Circ.ctrl (GExpr.add (.var "ppBase") (.var "mL"))
                    (Circ.Rz
                      (GExpr.add (GExpr.add (.var "ppBase") (GExpr.pow (.lit 2) (.var "w3")))
                        (.var "mH"))
                      (.lit 0))))))
          (Circ.seq
            (Circ.call "powerProductRelease"
              [.var "w3", .var "addrBase", .var "ppBase", r1E] MapExpr.idM)
          (Circ.seq
            (Circ.call "powerProductRelease"
              [.var "w3", GExpr.add (.var "addrBase") (.var "w3"),
               GExpr.add (.var "ppBase") (GExpr.pow (.lit 2) (.var "w3")), r2E] MapExpr.idM)
            (Circ.call "cxCascade"
              [GExpr.mul (.lit 2) (.var "w3"), .lit 3, GExpr.add (.var "dlogBase") (.lit 1),
               .lit 1, .var "addrBase"] MapExpr.idM))))))))) :=
  ⟨_, rfl, rfl, _, _, _, _, _, _, _, _, rfl⟩

set_option maxHeartbeats 2000000 in
/-- **`gUnloop3`'s CIRCUIT HALF.**  Ten statements; fuel `f + 47`, computed in §30d's
    header and independently confirmed by the pre-flight's `fuel 48, GROUND, fuel-stable`.

THE ARGUMENTS ARE `.lit`s HERE, AND THAT IS §23d's DELIBERATE NARROWING.  `gUnloop3` is called
from `gOnePrime` under no binder of its own, so nothing needs it at arbitrary argument
expressions; the lemmas that ARE spent under a binder — `gUnloop3Step_elab_cost` (§29) and
`gUnloop3Round_elab_cost`/`gUnloop3HalfA_elab_cost`/`_HalfB_` above — are all fully general, and
those are the ones the four loop levels apply. -/
theorem gUnloop3_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv vCv vAv rcv cbv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hw : 1 ≤ w3v) (hf : 5 ≤ f) :
    (elabAt gGadgets aenv (f + 47) eenv
        (Circ.call "gUnloop3"
          [.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit vCv, .lit vAv, .lit rcv, .lit cbv] mm)).costN?
            0 lenv aenv
      = some (u3Total w3v W3av W3bv e mdv tv vCv tanf tbar) := by
  obtain ⟨d, hfind, hparams, mzE, qE, sE, cE, vcE, r1E, r2E, vq, hbody⟩ := gUnloop3_defines
  rw [show f + 47 = f + 46 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 46) eenv hfind
        [GExpr.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv,
         .lit abv, .lit pbv, .lit hbv, .lit tv, .lit vCv, .lit vAv, .lit rcv, .lit cbv] hm,
      hparams, hbody,
      show f + 46 = f + 37 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gUnloop3Rounds_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w3v W3av W3bv e mdv tv tanf tbar hanf hbar rfl rfl rfl rfl rfl rfl hw hf)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (mzDescending_elab_cost eenv lenv (f + 38) _ _ _ _ MapExpr.idM rfl (e + 2) rfl)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_mx_band eenv lenv (f + 38) _ _ _ _ (e + 2) rfl)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 39) _ _ _ _ _ MapExpr.idM rfl (2 * w3v) rfl)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 34) _ _ _ MapExpr.idM rfl w3v rfl hw)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 33) _ _ _ MapExpr.idM rfl w3v rfl hw)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gParityGrid_cost eenv lenv (f + 34) _ _ _ _ _ _ _ w3v w3v rfl (fun _ => rfl) rfl)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 25) _ _ _ _ MapExpr.idM rfl w3v rfl)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 24) _ _ _ _ MapExpr.idM rfl w3v rfl)
    (cxCascade_elab_cost eenv lenv (f + 34) _ _ _ _ _ MapExpr.idM rfl (2 * w3v) rfl)
    ))))))))) ?_
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, u3Total, mzDescCost,
      mxDescCost, cxCascadeCost, ppCost, ppRelCost, Cost.mk.injEq]
    and_intros <;> first | omega | trivial


/-! ### §30f THE LEDGER REDUCTIONS — and where the reflection is actually SPENT

FOUR OF THE FIVE KEYS DO NOT SEE THE CUBE.  `u3StepCost`'s `t`, `toff`, `rot` and `meas` fields
do not mention `tv` at all, so their double Σs collapse by `Finset.sum_const` and the reflection is
not needed — and, more to the point, would not be DETECTABLE on them.  `clifford` is the only key
that reads a table through the cube, so it is the only place `u3_double_reflect_A`/`_B` are spent.
That asymmetry is checked, not asserted: §30i's table-not-blind control shows the four collapse to
the same numbers with the tables zeroed and `clifford` does not. -/

theorem u3Total_toff_eq (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat) :
    (u3Total w3 W3a W3b e md tv vC tanf tbar).toff
      = (W3a - 2) * 2 * W3b
          * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1))
        + 2 * (2 ^ w3 - w3 - 1) := by
  simp only [u3Total, sumCost, u3Round, u3TripA, u3TripB, u3StepCost, ppCost,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem u3Total_meas_eq (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat) :
    (u3Total w3 W3a W3b e md tv vC tanf tbar).meas
      = (W3a - 2) * 2 * W3b
          * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
        + 2 * (e + 1 + 1) + 2 * (2 ^ w3 - w3 - 1) := by
  simp only [u3Total, sumCost, u3Round, u3TripA, u3TripB, u3StepCost, ppRelCost,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- the `t` key is `7 ×` the `toffoli` key, SUMMAND BY SUMMAND — including the tail's. -/
theorem u3Total_t_eq (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat) :
    (u3Total w3 W3a W3b e md tv vC tanf tbar).t
      = 7 * (u3Total w3 W3a W3b e md tv vC tanf tbar).toff := by
  simp only [u3Total, sumCost, u3Round, u3TripA, u3TripB, u3StepCost, ppCost,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem u3Total_rot_eq (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat) :
    (u3Total w3 W3a W3b e md tv vC tanf tbar).rot = 0 := by
  simp only [u3Total, sumCost, u3Round, u3TripA, u3TripB, u3StepCost, Finset.sum_const,
    Finset.card_range, smul_eq_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

set_option maxHeartbeats 1000000 in
/-- **THE CLIFFORD KEY, WITH BOTH REFLECTIONS SPENT.**  THE HYPOTHESES `2 ≤ W3a` AND
    `0 < W3b` ARE CONJUNCTS 3 AND 4 OF `spec gUnloop3`'s OWN `requires`, not conveniences: without
    them the ℕ-monus indices `W3a-1-u2` and `W3b-1-k2` clamp and the two `Finset.sum_congr`s inside
    `u3_double_reflect_A`/`_B` are FALSE.  `gUnloop3_column_is_satisfiable` checks both numerically
    along with the other twelve. -/
theorem u3Total_cliff_eq (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    (u3Total w3 W3a W3b e md tv vC tanf tbar).cliff
      = (∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
           (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + k) * 2 ^ (2 * w3))
             tanf tbar).cliff)
        + (∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
             (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + W3b + k) * 2 ^ (2 * w3))
               tanf tbar).cliff)
        + (W3a - 2) * 4 * (e + 1 + 1) + 3 * (e + 1 + 1) + 4 * w3
        + (cliffPPTotalN w3 + cliffPPTotalN w3 + 3 * (2 ^ w3 * 2 ^ w3)) := by
  have hA : (∑ u2 ∈ Finset.range (W3a - 2), ∑ k2 ∈ Finset.range W3b,
        (u3TripA w3 W3a W3b e md tv tanf tbar u2 k2).cliff)
      = ∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
          (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + k) * 2 ^ (2 * w3))
            tanf tbar).cliff :=
    u3_double_reflect_A w3 W3a W3b tv hWa hWb (fun c => (u3StepCost w3 e md c tanf tbar).cliff)
  have hB : (∑ u2 ∈ Finset.range (W3a - 2), ∑ k2 ∈ Finset.range W3b,
        (u3TripB w3 W3a W3b e md tv tanf tbar u2 k2).cliff)
      = ∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
          (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + W3b + k) * 2 ^ (2 * w3))
            tanf tbar).cliff :=
    u3_double_reflect_B w3 W3a W3b tv hWa hWb (fun c => (u3StepCost w3 e md c tanf tbar).cliff)
  -- `Finset.sum_add_distrib` IS AN EQUATION, NOT A BOUND.  A `≤` here would make the column
  -- true and untestable; the two constant statements of each round have to come OUT of the sum
  -- exactly, which is what turns them into `(W3a-2) * …` and matches `cliffU3`'s own factor.
  simp only [u3Total, sumCost, u3Round, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  rw [hA, hB]
  -- `e + 1 + 1` AND `e + 2` ARE THE SAME NUMBER AND TWO DIFFERENT ATOMS TO `omega`.  MEASURED:
  -- without this line the failure report lists `↑(W3a-2) * ↑(3*(e+1+1))` and `↑(W3a-2) * ↑(3*(e+2))`
  -- as SEPARATE atoms `d` and `l` —
  -- a counterexample that reads as an arithmetic failure and is nothing of the kind.  `u3Total`
  -- says `e+2` (it is built from `ell = e+1` plus one) and `cliffU3`'s `ellW + 1` says `e+1+1`.
  simp only [show e + 1 + 1 = e + 2 from rfl]
  -- THE LEAF COSTS ARE LEFT **FOLDED**, ON PURPOSE.  `omega` does not reduce a structure
  -- projection, so `(ppCost w3).cliff` stays an opaque atom — which is exactly what is wanted:
  -- the identity is then LINEAR in those atoms and `hpp` supplies the one fact relating them.
  -- Unfolding them first (my earlier version) puts `2^w3` and `2^w3 − w3 − 1` into the system and
  -- buys nothing, because the identity never needed to look inside either.
  have hpp : 2 * (ppCost w3).cliff + 2 * (ppRelCost w3).cliff
      = cliffPPTotalN w3 + cliffPPTotalN w3 := by
    simp only [ppCost, ppRelCost, cliffPPTotalN]
    omega
  -- the ONE nonlinear step, and after §30b's `4*(e+2)` it is pure ASSOCIATIVITY.
  have hassoc : (W3a - 2) * (4 * (e + 2)) = (W3a - 2) * 4 * (e + 2) := by ring
  omega

end FormalRV.Audit.Gidney2025.ResourceProof
