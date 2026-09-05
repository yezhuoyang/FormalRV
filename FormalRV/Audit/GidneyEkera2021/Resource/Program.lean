/-
  FormalRV.Audit.GidneyEkera2021.Resource.Program — §24: **`ge2021Ideal`, THE WHOLE-PROGRAM
  COLUMN, AT AN ADMISSIBLE POINT.**

  ∀-quantified in all fourteen parameters and both tables (§24d), welded to the elaborated call
  (§24f), with every `requires` conjunct checked at the point (§24e) and the negative controls
  that exclude a table-blind or a one-coset-prep cost (§24g).

  Split out of `GidneyEkera2021/ResourceProof.lean` on 2026-08-26; content byte-identical.
-/
import FormalRV.Audit.GidneyEkera2021.Resource.Chain
open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- ⚠ `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is OFF above.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §24 ★★★★★★ `ge2021Ideal` — **THE WHOLE-PROGRAM COLUMN, AT AN ADMISSIBLE POINT**

★★★ PRE-FLIGHT FIRST.  `ge2021Ideal` is `UNPRICEABLE` on the bare grid — 14400 tries, 14400
discarded, refused most often by `nA % wExp = 0` — so it was seeded:

```
lake env lean --run scripts/ProbeSpecPreflight.lean FormalRV/Audit/GidneyEkera2021/60_GE2021.prog \
  --only ge2021Ideal --points 40 \
  --pin wExp=2,wMul=2,W=2,bits=4,gSep=2,pieceLen=2,numMults=2,numWinMul=2,numWin=2,tSize=4,\
nA=4,ehM=4,ehL=0,ehD=8,N=15,Ninv=15,cm=1,pBase=0,wBase=10,addrZone=20,accBase=52,addBase=56,\
expWire=61,recBase=65,ctrl=69
```
→ **AGREES**, `1 tried, 0 DISCARDED for failing requires, 1 kept`, all five constrained keys equal:
`toffoli 296 · t 2078 · clifford 1937 · rot 6 · meas 166`.  **THE POINT SATISFIES THE BLOCK'S OWN
`requires`, AND THAT IS THE WHOLE DIFFERENCE FROM CainXu's §21h**, which was welded at a point
violating five conjuncts and was refuted at the first admissible one.  §24e checks every conjunct
again, by hand and (where decidable) in Lean.

## ★★ THE SUBJECT IS NOT A `Circ.call`

`ge2021Ideal` is a `program` block, so it is ABSENT from `geGadgets` (`ge2021Ideal_is_not_a_gadget`
below is that fact as a theorem).  The subject is `elabAt geGadgets aenv 42 env geProgC`, where
`geProgC` is `prog_def` — the file's own program circuit.  ⚠ A future agent must NOT reach for the
`.call` shape: there is nothing to find.

⚠⚠ AND `CainXu2026/PPMTransport.lean`'s CLAIM THAT GE2021 "does not come through `parseChecked`,
so there is no `Circ` for the left-hand side" IS **RETRACTED HERE**: `prog_env geGadgets` has always
gone through `parseChecked` (`FromProg.lean:elabProgEnv`), so the file parses, and `prog_def geProgC`
in `Resource/Bindings.lean` binds the `Circ`.

## ⚠ THE FUEL FLOOR IS 42, FITTED AS `last-bad + 1` AT TWO WIDTHS

`scripts/ge_probe_top.lean` sweeps 0…64 at `numMults = 2` and at `numMults = 3`: `none` at 41,
`some` at 42, **at both**, and the vector is unchanged at 42, 50, 55, 60, 70 and 96.  ⚠ NOT "raise
it until it stops moving" (rule 2 — trustworthy fuel is not an up-set); the floor was located from
below at two points and the plateau checked afterwards.  ★ And the elaborate is GROUND **and**
`freeVars`-clean at 42: the probe reads `(hasCall = false, freeVars = [])`, which is rule 1 — a
free loop variable prices as `0` and `hasCall` cannot see it.

## ⚠⚠ WHAT THIS COLUMN IS AND IS NOT

The SPEC half (§24d) is `∀`-quantified in all fourteen parameters and both tables.  The CIRCUIT half
is **at one point**, because `Circ.cost?` returns a vector only once every `.call` is peeled, and
the program's own top level is not a gadget so there is no `elab_call_idM` to peel it symbolically.
Which keys: `toffoli t clifford rot meas`.  The block also declares `qubits`; `specCostOK` reads it
as `True` and **this file does not prove the qubit column**. -/

/-- ★ The program is NOT in the gadget environment — `prog_env` binds gadgets only.  This is the
`measadder-is-a-program-block-so-its-row-is-unstatable` shape; here `prog_def` supplies what is
missing, and this theorem says which door was used. -/
theorem ge2021Ideal_is_not_a_gadget : GadgetEnv.find geGadgets "ge2021Ideal" = none := rfl

/-- …and the program circuit is not already inlined: it still carries calls before elaboration. -/
theorem geProgC_has_calls : Circ.hasCall geProgC = true := rfl

/-! ### §24a THE MISSING `Ctx`-GENERAL VALUE LEMMA — `regWidth` AT AN ARBITRARY CONTEXT

⚠ §9b's `regWidth_value` is PINNED to `geCtxR`, and a `Ctx`-pinned value lemma cannot be spent
here (the lesson §19b and §20a each paid for once).  This is the same proof at an arbitrary `Ctx`
and arbitrary argument `SExpr`s. -/

def regWidthN (b g p : Nat) : Nat := (b + g - 1) / g * (2 * p + 1)

theorem regWidth_value_gen (F : Nat) (c : Ctx) (BE GE PE : SExpr) (b g p : Nat)
    (hbg : 1 ≤ b + g)
    (hB : ∀ f, SExpr.evalF geDefs f c BE = ((b : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c GE = ((g : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF geDefs f c PE = ((p : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "regWidth" [BE, GE, PE])
      = ((regWidthN b g p : ℕ) : ℂ) := by
  simp only [regWidthN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "regWidth" "bits" "gSep" "pieceLen" _ regWidth_lookup (F + 2) c BE GE PE,
      hB (F + 2), hG (F + 2), hP (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                      :: ("pieceLen", ((p : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hright : SExpr.evalF geDefs (F + 2) c1 (.add (.mul (.lit 2) (.var "pieceLen")) (.lit 1))
      = ((2 * p + 1 : ℕ) : ℂ) :=
    evalF_add_nat geDefs (F + 2) c1 _ _ (2 * p) 1
      (evalF_mul_nat geDefs (F + 2) c1 _ _ 2 p (evalF_lit_any geDefs (F + 2) c1 2)
        (by rw [evalF_var_any]; exact l3))
      (evalF_lit_any geDefs (F + 2) c1 1)
  have hpc : SExpr.evalF geDefs (F + 2) c1 (.app "pieceCount" [.var "bits", .var "gSep"])
      = (((b + g - 1) / g : ℕ) : ℂ) := by
    rw [show F + 2 = (F + 1) + 1 from rfl,
        evalF_app2_unfold "pieceCount" "bits" "gSep" _ pieceCount_lookup (F + 1) c1
          (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, l1, l2]
    set c2 : Ctx :=
      { c1 with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) :: c1.vars } with hc2
    have m1 : c2.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    have m2 : c2.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    rw [show F + 1 = F + 1 from rfl,
        evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup F c2 (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, m1, m2]
    set c3 : Ctx :=
      { c2 with vars := ("x", ((b : ℕ) : ℂ)) :: ("y", ((g : ℕ) : ℂ)) :: c2.vars } with hc3
    have n1 : c3.lookupVar "x" = ((b : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    have n2 : c3.lookupVar "y" = ((g : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    exact evalF_fdiv_nat geDefs F c3 _ _ (b + g - 1) g
      (evalF_sub_nat geDefs F c3 _ _ (b + g) 1 hbg
        (evalF_add_nat geDefs F c3 _ _ b g
          (by rw [evalF_var_any]; exact n1) (by rw [evalF_var_any]; exact n2))
        (evalF_lit_any geDefs F c3 1))
      (by rw [evalF_var_any]; exact n2)
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ ((b + g - 1) / g) (2 * p + 1) hpc hright

/-! ### §24b THE CLOSED FORM — the eight `define`s the top line reads, and nothing invented -/

def toffCosetPrepN (bits cm : Nat) : Nat := cm * (2 * bits) + bits * (2 * bits) + 2 * bits

def cliffCosetPrepN (bits cm nn ninv kv : Nat) : Nat :=
  cm + mulFromLowCliffN bits nn ninv cm
    + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits)

def tIdealReadN (weV nA mv : Nat) : Nat :=
  2 * ∑ i ∈ Finset.range weV, min (ladderLenN weV nA mv i) 1

def rotIdealReadN (weV nA mv : Nat) : Nat :=
  2 * ∑ i ∈ Finset.range weV, (ladderLenN weV nA mv i - 1)

def cliffIdealReadN (weV nA mv : Nat) : Nat :=
  weV + 2 * ∑ i ∈ Finset.range weV, ladderLenN weV nA mv i

/-- ★★★ THE WHOLE PROGRAM'S COST, spelled in the NESTING the artifact's own `resource` line parses
to — two coset preparations, the lookup-addition chain, the ideal-QFT readout ladder and the two
measurement bands. -/
def topCost (bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat) (tT tB : Nat → Nat) : Cost :=
  { toff := 2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm,
    t := 7 * (2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm)
         + ∑ mv ∈ Finset.range nm, tIdealReadN weV nA mv,
    cliff := ((((cliffCosetPrepN bits cm nn ninv 1 + cliffCosetPrepN bits cm nn ninv 0
                  + nm * weV) + 1)
                + modExpCliffN weV wmV Wv bits g p nm nwm tsz tT tB)
               + ∑ mv ∈ Finset.range nm, cliffIdealReadN weV nA mv)
             + 2 * nm * weV,
    rot := ∑ mv ∈ Finset.range nm, rotIdealReadN weV nA mv,
    meas := (measLaChainN weV wmV Wv nm nwm + nm * weV) + regWidthN bits g p }

/-! ### §24c THE CONTEXT AND THE PARSE PIN -/

/-- ⚠ THIRTEEN names and TWO tables.  A name missing here reads as `0` (`specFreeName` vacuity) and
the column would be about a different number — `cliffLaChain` alone reads nine of them. -/
noncomputable def geCtxTop (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat)
    (tT tB : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv),
                        ("wExp", weV), ("wMul", wmV), ("W", Wv), ("gSep", g), ("pieceLen", p),
                        ("numMults", nm), ("numWinMul", nwm), ("tSize", tsz), ("nA", nA)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem geCtxTop_vars (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat)
    (tT tB : Nat → Nat) :
    (geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("cm", ((cm : ℕ) : ℂ)),
       ("N", ((nn : ℕ) : ℂ)), ("Ninv", ((ninv : ℕ) : ℂ)), ("wExp", ((weV : ℕ) : ℂ)),
       ("wMul", ((wmV : ℕ) : ℂ)), ("W", ((Wv : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)),
       ("pieceLen", ((p : ℕ) : ℂ)), ("numMults", ((nm : ℕ) : ℂ)),
       ("numWinMul", ((nwm : ℕ) : ℂ)), ("tSize", ((tsz : ℕ) : ℂ)),
       ("nA", ((nA : ℕ) : ℂ))] := rfl

theorem geCtxTop_lookupT (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat)
    (tT tB : Nat → Nat) (j : Nat) :
    (geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB).lookupArr "T" j
      = ((tT j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxTop]

theorem geCtxTop_lookupTbar (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat)
    (tT tB : Nat → Nat) (j : Nat) :
    (geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB).lookupArr "Tbar" j
      = ((tB j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxTop]

/-- ⚠ SIX entries — the block declares `qubits` as well, and `specCostOK` reads that one as `True`.
Every list below was read off the artifact (`scripts/ge_probe_topres.lean`), not transcribed. -/
theorem ge2021Ideal_resource_is_the_parse :
    geTopReq.resource =
      [ (ResKey.toffoli,
         .add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
              (.app "toffLaChain"
                [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                 .var "numMults", .var "numWinMul"]))
      , (ResKey.t,
         .add (.mul (.lit 7)
                 (.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
                       (.app "toffLaChain"
                         [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                          .var "numMults", .var "numWinMul"])))
              (.sum "m" (.var "numMults")
                (.app "tIdealRead" [.var "wExp", .var "nA", .var "m"])))
      , (ResKey.clifford,
         .add
           (.add
             (.add
               (.add
                 (.add
                   (.add
                     (.app "cliffCosetPrep"
                       [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1])
                     (.app "cliffCosetPrep"
                       [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0]))
                   (.mul (.var "numMults") (.var "wExp")))
                 (.lit 1))
               (.app "cliffLaChain"
                 [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep",
                  .var "pieceLen", .var "numMults", .var "numWinMul", .var "tSize"]))
             (.sum "m" (.var "numMults")
               (.app "cliffIdealRead" [.var "wExp", .var "nA", .var "m"])))
           (.mul (.mul (.lit 2) (.var "numMults")) (.var "wExp")))
      , (ResKey.rot,
         .sum "m" (.var "numMults")
           (.app "rotIdealRead" [.var "wExp", .var "nA", .var "m"]))
      , (ResKey.meas,
         .add (.add (.app "measLaChain"
                      [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
                    (.mul (.var "numMults") (.var "wExp")))
              (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.qubits,
         .add (.add (.add (.add
                (.mul (.lit 2) (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]))
                (.mul (.var "numWinMul") (.app "zoneStride" [.var "wExp", .var "wMul"])))
                (.mul (.lit 2) (.var "bits")))
                (.mul (.mul (.lit 2) (.var "numMults")) (.var "wExp")))
              (.lit 2)) ] := rfl

/-! ### §24d ★★★★★★ THE SPEC HALF — ∀-QUANTIFIED IN ALL FOURTEEN PARAMETERS AND BOTH TABLES -/

set_option maxHeartbeats 4000000 in
theorem ge2021Ideal_R_count_parsed (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ bits + g) (hninv : ninv ≤ 2 ^ bits) :
    specCostOK geTopReq geDefs 64
      (geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB)
      (topCost bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB) := by
  set c : Ctx := geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB with hc
  have lb : ∀ f, SExpr.evalF geDefs f c (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lcm : ∀ f, SExpr.evalF geDefs f c (.var "cm") = ((cm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have ln : ∀ f, SExpr.evalF geDefs f c (.var "N") = ((nn : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have li : ∀ f, SExpr.evalF geDefs f c (.var "Ninv") = ((ninv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lwe : ∀ f, SExpr.evalF geDefs f c (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lwm : ∀ f, SExpr.evalF geDefs f c (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lW : ∀ f, SExpr.evalF geDefs f c (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lg : ∀ f, SExpr.evalF geDefs f c (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lp : ∀ f, SExpr.evalF geDefs f c (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lnm : ∀ f, SExpr.evalF geDefs f c (.var "numMults") = ((nm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lnwm : ∀ f, SExpr.evalF geDefs f c (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lts : ∀ f, SExpr.evalF geDefs f c (.var "tSize") = ((tsz : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lna : ∀ f, SExpr.evalF geDefs f c (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
    intro j; rw [hc]; exact geCtxTop_lookupT dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB j
  have harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
    intro j; rw [hc]
    exact geCtxTop_lookupTbar dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB j
  -- the two coset preparations
  have hcp : SExpr.evalF geDefs 64 c (SExpr.app "toffCosetPrep" [.var "bits", .var "cm"])
      = ((toffCosetPrepN bits cm : ℕ) : ℂ) :=
    toffCosetPrep_value 60 c _ _ bits cm lb lcm
  have hcc1 : SExpr.evalF geDefs 64 c
      (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1])
      = ((cliffCosetPrepN bits cm nn ninv 1 : ℕ) : ℂ) :=
    cliffCosetPrep_value 58 c _ _ _ _ _ bits cm nn ninv 1 hninv lb lcm ln li
      (fun f => evalF_lit_any geDefs f c 1)
  have hcc0 : SExpr.evalF geDefs 64 c
      (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0])
      = ((cliffCosetPrepN bits cm nn ninv 0 : ℕ) : ℂ) :=
    cliffCosetPrep_value 58 c _ _ _ _ _ bits cm nn ninv 0 hninv lb lcm ln li
      (fun f => evalF_lit_any geDefs f c 0)
  -- the lookup-addition chain, §23's three
  have htl : SExpr.evalF geDefs 64 c
      (SExpr.app "toffLaChain"
        [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen", .var "numMults",
         .var "numWinMul"])
      = ((toffLaChainN weV wmV bits g p nm nwm : ℕ) : ℂ) :=
    toffLaChain_value 59 c _ _ _ _ _ _ _ weV wmV bits g p nm nwm hbg lwe lwm lb lg lp lnm lnwm
  have hml : SExpr.evalF geDefs 64 c
      (SExpr.app "measLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
      = ((measLaChainN weV wmV Wv nm nwm : ℕ) : ℂ) :=
    measLaChain_value 59 c _ _ _ _ _ weV wmV Wv nm nwm lwe lwm lW lnm lnwm
  have hcl : SExpr.evalF geDefs 64 c
      (SExpr.app "cliffLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "numMults", .var "numWinMul", .var "tSize"])
      = ((modExpCliffN weV wmV Wv bits g p nm nwm tsz tT tB : ℕ) : ℂ) :=
    cliffLaChain_value 57 c _ _ _ _ _ _ _ _ _ weV wmV Wv bits g p nm nwm tsz tT tB hbg
      lwe lwm lW lb lg lp lnm lnwm lts harrT harrB
  have hrw : SExpr.evalF geDefs 64 c
      (SExpr.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      = ((regWidthN bits g p : ℕ) : ℂ) :=
    regWidth_value_gen 61 c _ _ _ bits g p hbg lb lg lp
  -- ★ THE THREE READOUT `Σ`s — one shape, three wrappers, exactly as §18's `ladderSum_value` says
  have hsum : ∀ (nmv : String) (gg : Nat → Nat),
      (∀ (mv : Nat), SExpr.evalF geDefs 64 (c.withVar "m" ((mv : ℕ) : ℂ))
        (SExpr.app nmv [.var "wExp", .var "nA", .var "m"]) = ((gg mv : ℕ) : ℂ)) →
      SExpr.evalF geDefs 64 c
          (.sum "m" (.var "numMults") (.app nmv [.var "wExp", .var "nA", .var "m"]))
        = ((∑ mv ∈ Finset.range nm, gg mv : ℕ) : ℂ) := by
    intro nmv gg hcell
    exact geSumF 64 c "m" (.var "numMults") _ nm gg
      (by rw [lnm 64]; simp only [toN, toI_natCast, Int.toNat_natCast])
      (fun j _ => hcell j)
  have hcellT : ∀ mv : Nat, SExpr.evalF geDefs 64 (c.withVar "m" ((mv : ℕ) : ℂ))
      (SExpr.app "tIdealRead" [.var "wExp", .var "nA", .var "m"])
      = ((tIdealReadN weV nA mv : ℕ) : ℂ) := by
    intro mv
    exact tIdealRead_value 61 (c.withVar "m" ((mv : ℕ) : ℂ)) _ _ _ weV nA mv
      (geUnder c "m" "wExp" ((mv : ℕ) : ℂ) weV (by decide) lwe)
      (geUnder c "m" "nA" ((mv : ℕ) : ℂ) nA (by decide) lna)
      (geSelfV c "m" mv)
  have hcellR : ∀ mv : Nat, SExpr.evalF geDefs 64 (c.withVar "m" ((mv : ℕ) : ℂ))
      (SExpr.app "rotIdealRead" [.var "wExp", .var "nA", .var "m"])
      = ((rotIdealReadN weV nA mv : ℕ) : ℂ) := by
    intro mv
    exact rotIdealRead_value 61 (c.withVar "m" ((mv : ℕ) : ℂ)) _ _ _ weV nA mv
      (geUnder c "m" "wExp" ((mv : ℕ) : ℂ) weV (by decide) lwe)
      (geUnder c "m" "nA" ((mv : ℕ) : ℂ) nA (by decide) lna)
      (geSelfV c "m" mv)
  have hcellC : ∀ mv : Nat, SExpr.evalF geDefs 64 (c.withVar "m" ((mv : ℕ) : ℂ))
      (SExpr.app "cliffIdealRead" [.var "wExp", .var "nA", .var "m"])
      = ((cliffIdealReadN weV nA mv : ℕ) : ℂ) := by
    intro mv
    exact cliffIdealRead_value 61 (c.withVar "m" ((mv : ℕ) : ℂ)) _ _ _ weV nA mv
      (geUnder c "m" "wExp" ((mv : ℕ) : ℂ) weV (by decide) lwe)
      (geUnder c "m" "nA" ((mv : ℕ) : ℂ) nA (by decide) lna)
      (geSelfV c "m" mv)
  have hSumT := hsum "tIdealRead" (fun mv => tIdealReadN weV nA mv) hcellT
  have hSumR := hsum "rotIdealRead" (fun mv => rotIdealReadN weV nA mv) hcellR
  have hSumC := hsum "cliffIdealRead" (fun mv => cliffIdealReadN weV nA mv) hcellC
  have hnw : SExpr.evalF geDefs 64 c (.mul (.var "numMults") (.var "wExp"))
      = ((nm * weV : ℕ) : ℂ) := evalF_mul_nat geDefs 64 c _ _ nm weV (lnm 64) (lwe 64)
  have hcore : SExpr.evalF geDefs 64 c
      (.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
            (.app "toffLaChain"
              [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
               .var "numMults", .var "numWinMul"]))
      = ((2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm : ℕ) : ℂ) :=
    evalF_add_nat geDefs 64 c _ _ (2 * toffCosetPrepN bits cm)
      (toffLaChainN weV wmV bits g p nm nwm)
      (evalF_mul_nat geDefs 64 c _ _ 2 (toffCosetPrepN bits cm)
        (evalF_lit_any geDefs 64 c 2) hcp)
      htl
  intro key val hmem
  rw [ge2021Ideal_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq
      (m := 2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm) hcore
  · exact toI_of_natCast_eq
      (m := 7 * (2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm)
              + ∑ mv ∈ Finset.range nm, tIdealReadN weV nA mv)
      (evalF_add_nat geDefs 64 c _ _
        (7 * (2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm))
        (∑ mv ∈ Finset.range nm, tIdealReadN weV nA mv)
        (evalF_mul_nat geDefs 64 c _ _ 7
          (2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm)
          (evalF_lit_any geDefs 64 c 7) hcore)
        hSumT)
  · refine toI_of_natCast_eq
      (m := ((((cliffCosetPrepN bits cm nn ninv 1 + cliffCosetPrepN bits cm nn ninv 0
                 + nm * weV) + 1)
               + modExpCliffN weV wmV Wv bits g p nm nwm tsz tT tB)
              + ∑ mv ∈ Finset.range nm, cliffIdealReadN weV nA mv)
            + 2 * nm * weV) ?_
    refine evalF_add_nat geDefs 64 c _ _ _ (2 * nm * weV) ?_ ?_
    · refine evalF_add_nat geDefs 64 c _ _ _
        (∑ mv ∈ Finset.range nm, cliffIdealReadN weV nA mv) ?_ hSumC
      refine evalF_add_nat geDefs 64 c _ _ _
        (modExpCliffN weV wmV Wv bits g p nm nwm tsz tT tB) ?_ hcl
      refine evalF_add_nat geDefs 64 c _ _ _ 1 ?_ (evalF_lit_any geDefs 64 c 1)
      refine evalF_add_nat geDefs 64 c _ _ _ (nm * weV) ?_ hnw
      exact evalF_add_nat geDefs 64 c _ _ (cliffCosetPrepN bits cm nn ninv 1)
        (cliffCosetPrepN bits cm nn ninv 0) hcc1 hcc0
    · exact evalF_mul_nat geDefs 64 c _ _ (2 * nm) weV
        (evalF_mul_nat geDefs 64 c _ _ 2 nm (evalF_lit_any geDefs 64 c 2) (lnm 64)) (lwe 64)
  · exact toI_of_natCast_eq (m := ∑ mv ∈ Finset.range nm, rotIdealReadN weV nA mv) hSumR
  · exact toI_of_natCast_eq
      (m := (measLaChainN weV wmV Wv nm nwm + nm * weV) + regWidthN bits g p)
      (evalF_add_nat geDefs 64 c _ _ (measLaChainN weV wmV Wv nm nwm + nm * weV)
        (regWidthN bits g p)
        (evalF_add_nat geDefs 64 c _ _ (measLaChainN weV wmV Wv nm nwm) (nm * weV) hml hnw)
        hrw)
  · trivial   -- `qubits` : NOT constrained by `specCostOK`

/-! ### §24e ⚠ THE POINT, AND EVERY `requires` CONJUNCT CHECKED

`bits = 4, cm = 1, N = Ninv = 15, wExp = wMul = W = gSep = pieceLen = 2, numMults = 2,
numWin = 2, numWinMul = 2, tSize = 4, nA = 4, ehM = 4, ehL = 0, ehD = 8`, layout
`pBase 0 · wBase 10 · addrZone 20 · accBase 52 · addBase 56 · expWire 61 · recBase 65 · ctrl 69`,
`dim = 4096`.  `regWidth(4,2,2) = 10`, `pieceCount(4,2) = 2`, `zoneStride(2,2) = 2·4 + 2² + 2² = 16`.

* `0 < wExp` ✓ · `0 < numMults` ✓ · `0 < nA` ✓ · **`nA % wExp = 0`** — `4 % 2 = 0` ✓
  ★ the conjunct that made the un-pinned grid `UNPRICEABLE` (8148 of 14400 refusals);
* `0 < cm` ✓ · `cm ≤ bits` — `1 ≤ 4` ✓;
* `N % 2 = 1` — `15` odd ✓ · `N < 2^bits` — `15 < 16` ✓ · `N·Ninv % 2^bits = 1` — `225 % 16 = 1` ✓ ·
  `Ninv < 2^bits` ✓;
* `tSize = 2^W` — `4 = 2²` ✓ · `0 < numWinMul` ✓;
* `numWinMul·wMul ≥ pieceCount·pieceLen` — `2·2 = 4 ≥ 2·2 = 4` ✓;
* `numWinMul = ceilDiv(pieceCount·pieceLen, wMul)` — `⌈4/2⌉ = 2` ✓;
* `2 ≤ ehM` — `2 ≤ 4` ✓ · `ehD < 2^ehM` — `8 < 16` ✓;
* `nA = ehL + ehM` — `4 = 0 + 4` ✓ · `numMults·wExp − nA = ehL` — `4 − 4 = 0` ✓;
* `4·N ≤ ehD²` — `60 ≤ 64` ✓;
* **the Ekerå–Håstad factor conjuncts.**  `ehD² − 4N = 64 − 60 = 4`, `isqrt 4 = 2`, so
  `ehFactorHigh(8,15) = (8+2)/2 = 5` and `ehFactorLow(8,15) = (8−2)/2 = 3`.  Then
  `ehRootEq(5,8,15)` is `25 + 15 = 40 = 8·5` ✓, `ehRootEq(3,8,15)` is `9 + 15 = 24 = 8·3` ✓, and
  `1 < 3` ✓.  ★ `N = 15 = 3·5` is an odd COMPOSITE — CainXu's §21j records that `N` PRIME makes
  this conjunct set EMPTY, which is why `N = 3` cannot be used;
* `ge2021Layout`: `0+10 ≤ 10` ✓ · `10+10 ≤ 20` ✓ · `20 + 2·16 = 52 ≤ 52` ✓ · `52+4 = 56 ≤ 56` ✓ ·
  `56+4+1 = 61 ≤ 61` ✓ · `61 + 2·2 = 65 ≤ 65` ✓ · `65 + 2·2 = 69 ≤ 69` ✓ · `69 < 4096` ✓.

⚠ ALL of the above are ALSO checked by the pre-flight against the PARSED `requires` — it reports
`0 DISCARDED`, which is the machine-checked form of this list.  The decidable core is restated in
Lean below so the list is not merely prose. -/

/-- ⚠ THE ARITHMETIC CONJUNCTS, IN LEAN.  The `eh` factor conjuncts are stated at the two roots
`ehFactorLow(8,15) = 3` and `ehFactorHigh(8,15) = 5` — which is what `isqrt(8² − 4·15) = 2` makes
them — so this is the `ehRootEq` predicate itself, decided.  ⚠ `isqrt` is witnessed by
`2 · 2 = 8·8 − 4·15` (an EXACT square, so no rounding question arises) rather than by `Nat.sqrt`,
which is well-founded and does not reduce under `decide`. -/
theorem ge2021Ideal_point_arithmetic_holds :
    (0 < 2 ∧ 0 < 2 ∧ 0 < 4 ∧ 4 % 2 = 0)
    ∧ (0 < 1 ∧ 1 ≤ 4)
    ∧ (15 % 2 = 1 ∧ 15 < 2 ^ 4 ∧ 15 * 15 % 2 ^ 4 = 1 ∧ 15 < 2 ^ 4)
    ∧ (4 = 2 ^ 2 ∧ 0 < 2)
    ∧ (2 * 2 ≥ ((4 + 2 - 1) / 2) * 2 ∧ 2 = ((4 + 2 - 1) / 2 * 2 + 2 - 1) / 2)
    ∧ (2 ≤ 4 ∧ 8 < 2 ^ 4)
    ∧ (4 = 0 + 4 ∧ 2 * 2 - 4 = 0)
    ∧ (4 * 15 ≤ 8 * 8)
    ∧ (5 * 5 + 15 = 8 * 5 ∧ 3 * 3 + 15 = 8 * 3 ∧ 1 < 3)
    ∧ (2 * 2 = 8 * 8 - 4 * 15 ∧ (8 + 2) / 2 = 5 ∧ (8 - 2) / 2 = 3) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-- …and the LAYOUT conjuncts, with `regWidth(4,2,2)` and `zoneStride(2,2)` spelled out. -/
theorem ge2021Ideal_point_layout_holds :
    regWidthN 4 2 2 = 10
    ∧ 0 + regWidthN 4 2 2 ≤ 10 ∧ 10 + regWidthN 4 2 2 ≤ 20
    ∧ 20 + 2 * (2 * (2 + 2) + 2 ^ ((2 + 2) / 2) + 2 ^ ((2 + 2) - (2 + 2) / 2)) ≤ 52
    ∧ 52 + 4 ≤ 56 ∧ 56 + 4 + 1 ≤ 61 ∧ 61 + 2 * 2 ≤ 65 ∧ 65 + 2 * 2 ≤ 69 ∧ 69 < 4096 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-! ### §24f ★★★★★★ THE WELD -/

def geTopT : Nat → Nat := fun j => (7 * j + 3) % 8
def geTopB : Nat → Nat := fun j => (5 * j + 1) % 8
def geTopTables : ArrEnv := [("T", geTopT), ("Tbar", geTopB)]

-- Migration 2026-09-04: the following is a historical cost witness. The current top
-- requires tSize = 2^(wExp+wMul), so its (2,2,4) values fail (the stride must be 16).
-- See Audit.TableLayout.ge_historical_witness_rejected; the counts remain historical.
/-- The admissible point, as the elaboration `VarEnv` — a `program` block's parameters arrive
this way, not as `Circ.call` arguments. -/
def geTopEnv : VarEnv :=
  [("dim", 4096), ("bits", 4), ("cm", 1), ("N", 15), ("Ninv", 15),
   ("pBase", 0), ("wBase", 10), ("accBase", 52), ("addBase", 56),
   ("wExp", 2), ("wMul", 2), ("W", 2), ("w", 4), ("gSep", 2), ("pieceLen", 2),
   ("addrZone", 20), ("expWire", 61), ("recBase", 65),
   ("numMults", 2), ("numWin", 2), ("numWinMul", 2), ("tSize", 4),
   ("ctrl", 69), ("cb", 0), ("nA", 4), ("ehM", 4), ("ehL", 0), ("ehD", 8)]

/-- ★★★ THE CIRCUIT HALF — the whole program, inlined at the fuel floor and priced. -/
theorem ge2021Ideal_program_prices_at_fortytwo_peels :
    (elabAt geGadgets geTopTables 42 geTopEnv geProgC).costN? 0 geTopEnv geTopTables
      = some { t := 2078, toff := 296, cliff := 1937, rot := 6, meas := 166 } := rfl

/-- ⚠⚠ **THE FUEL FLOOR IS REAL, AND THE `∃` IN `SpecCost` IS LOAD-BEARING.**  One peel less and
the same subject refuses to price at all, so a `∀`-shaped wrapper would be satisfied by a program
that returns no vector. -/
theorem ge2021Ideal_program_at_fortyone_peels_refuses :
    (elabAt geGadgets geTopTables 41 geTopEnv geProgC).costN? 0 geTopEnv geTopTables = none := rfl

/-- The bridge from §24d's closed forms to the five numerals §24f measured.  ⚠ `decide`, not `rfl`:
`popcN` is a bit fold and four of the five keys carry `Finset.range` sums. -/
theorem topCost_at_the_point :
    topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB
      = { t := 2078, toff := 296, cliff := 1937, rot := 6, meas := 166 } := by decide

-- Migration 2026-09-04: the admissibility claims in the following historical docstrings
-- do not apply to the current parsed top. SpecCost alone does not assert its requires.
set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **THE `ge2021Ideal` COLUMN, WELDED AT AN ADMISSIBLE POINT.**  The subject is
`prog_def geProgC` — the artifact's own program circuit — and the obligation is the artifact's own
`resource` block, read off disk by `qparmspec_def`.

⚠ AT ONE POINT ON THE CIRCUIT SIDE, and saying so is the point; the SPEC side (§24d) is general in
all fourteen parameters and both tables, so the residue is entirely on the circuit side and is
exactly "peel a `program` block symbolically", for which there is no `elab_call_idM`.
★ Unlike CainXu's §21h, the point here **satisfies every conjunct of the block's own `requires`** —
§24e, and the pre-flight's `0 DISCARDED`. -/
theorem ge2021Ideal_R_count_parsed_holds :
    SpecCost geTopEnv geTopTables (elabAt geGadgets geTopTables 42 geTopEnv geProgC)
      geTopReq geDefs 64 (geCtxTop 4096 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB) := by
  refine Meaning.SpecCost.intro ge2021Ideal_program_prices_at_fortytwo_peels ?_
  have h := ge2021Ideal_R_count_parsed 4096 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB
    (by norm_num) (by norm_num)
  rwa [topCost_at_the_point] at h

/-- ★ …and this IS the anti-vacuity certificate the other columns ship, because §24e's conjuncts
hold at the very point §24f welds at.  FOUR of the five keys are NONZERO, and `rot = 6` is the one
CainXu's readout ladder got wrong — here `nA % wExp = 0` is a `requires` conjunct and the ladder
agrees. -/
theorem ge2021Ideal_column_is_satisfiable :
    SpecCost geTopEnv geTopTables (elabAt geGadgets geTopTables 42 geTopEnv geProgC)
      geTopReq geDefs 64 (geCtxTop 4096 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB)
    ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).toff ≠ 0
    ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).t ≠ 0
    ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).cliff ≠ 0
    ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).rot ≠ 0
    ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).meas ≠ 0 :=
  ⟨ge2021Ideal_R_count_parsed_holds, by rw [topCost_at_the_point]; decide,
   by rw [topCost_at_the_point]; decide, by rw [topCost_at_the_point]; decide,
   by rw [topCost_at_the_point]; decide, by rw [topCost_at_the_point]; decide⟩

/-! ### §24g ⚠⚠ THE NEGATIVE CONTROLS -/

/-- ⚠⚠ **A COST THAT FORGETS ONE OF THE TWO COSET PREPARATIONS IS REFUTED.**  The program runs
`cosetPrepFromZero` twice — at `k = 1` and at `k = 0` — and the two differ only in the constant
added, so a one-preparation Toffoli count is short by exactly `toffCosetPrep(bits, cm)`.  Stated as
an EQUATION, not a bound. -/
theorem ge2021Ideal_refutes_a_single_coset_prep_cost
    (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ bits + g) (hninv : ninv ≤ 2 ^ bits) (hnz : toffCosetPrepN bits cm ≠ 0) :
    ¬ specCostOK geTopReq geDefs 64
        (geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB)
        { topCost bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB with
          toff := toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm } := by
  intro h
  have hgood := ge2021Ideal_R_count_parsed dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA
    tT tB hbg hninv
  have hmem : (ResKey.toffoli,
      (SExpr.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
                 (.app "toffLaChain"
                   [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                    .var "numMults", .var "numWinMul"])))
        ∈ geTopReq.resource := by
    rw [ge2021Ideal_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [topCost] at h2
  omega

/-- ⚠ …and the TABLE is load-bearing at the top too: at `T ≡ Tbar ≡ 0` the whole program's Clifford
column drops from `1937` to `1521` (the `cliffLaChain` term alone moves `1656 → 1240`), so the
column is genuinely a function of the lookup DATA and not of the parameters alone. -/
theorem ge2021Ideal_sees_the_table :
    (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).cliff = 1937
      ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 (fun _ => 0) (fun _ => 0)).cliff = 1521 :=
  ⟨by decide, by decide⟩

-- §24 — the whole-program column (2026-08-25)
#print axioms ge2021Ideal_is_not_a_gadget
#print axioms geProgC_has_calls
#print axioms regWidth_value_gen
#print axioms ge2021Ideal_resource_is_the_parse
#print axioms ge2021Ideal_R_count_parsed
#print axioms ge2021Ideal_point_arithmetic_holds
#print axioms ge2021Ideal_point_layout_holds
#print axioms ge2021Ideal_program_prices_at_fortytwo_peels
#print axioms ge2021Ideal_program_at_fortyone_peels_refuses
#print axioms topCost_at_the_point
#print axioms ge2021Ideal_R_count_parsed_holds
#print axioms ge2021Ideal_column_is_satisfiable
#print axioms ge2021Ideal_refutes_a_single_coset_prep_cost
#print axioms ge2021Ideal_sees_the_table

end FormalRV.Audit.GidneyEkera2021.ResourceProof

-- reparse-2026-08-29
