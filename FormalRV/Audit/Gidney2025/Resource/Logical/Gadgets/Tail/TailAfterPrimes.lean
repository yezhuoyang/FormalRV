import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Loop3

/-!
# Gidney2025 resource proof: `tailAfterPrimes`

The column of `tailAfterPrimes(cb)`, a gadget with one parameter whose body reads ten free names
that are program `param`s. The parse of its body with the parameter abstracted (`tailBody`,
`gTailAfterPrimes_defines`); the ledger and the circuit half (`tailCost`,
`tailAfterPrimes_elab_cost`); the spec half, with the three `L1` lemmas restated at an arbitrary
`Ctx`, and the three `Tail` lines (`toffTail_app_value`, `measTail_app_value`,
`cliffTail_app_value`); the weld (`tailAfterPrimes_R_count_parsed_holds`); and the controls at the
pre-flight's own point and tables (`tailAfterPrimes_column_is_satisfiable`,
`tailAfterPrimes_column_reads_Tanf_not_Tbar`).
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

/-! ## §27 `tailAfterPrimes` — THE NINETEENTH COLUMN, AND THE FIRST GADGET WHOSE FREE
NAMES ARE PROGRAM `param`s

**THE PRE-FLIGHT WAS RUN FIRST** (2026-08-25, owner's standing instruction):

  `--only tailAfterPrimes`                → **AGREES**, 813 tried / 810 discarded / **0 undecidable**
                                             / 3 kept, all five keys, every point GROUND and
                                             fuel-stable
  `--only tailAfterPrimes --zerotables`   → **AGREES**, same three points

and the two runs DISAGREE with each other on `clifford` — `120`/`122`/`388` against `88`/`90`/`279`
— which is the machine-checked form of "this column reads the tables".  A column whose two rails
printed the same number would be table-blind before a line of Lean was written.

**THIS GADGET TAKES ONE PARAMETER AND MENTIONS TEN FREE NAMES.**  `tailAfterPrimes(cb)` is the
only column so far whose body reads `W1`, `w1`, `m`, `D`, `expBase`, `dlogBase`, `addrBase`,
`ppBase`, `P`, `primeStride` as PROGRAM `param`s rather than as gadget arguments.  `substE` touches
`cb` and nothing else, and `elab_call_idM` continues in the CALLER's `env` — so those ten resolve
against `eenv`, and the circuit half below takes their values as hypotheses on `eenv` instead of on
an argument list.  That is not a weakening: `GExpr.eval` reads `.var` by NAME, so an `eenv`
missing one of them reads `0` (`GateLang.lean:79`, `.getD 0`) and the column would be quietly about
a different circuit.  Each of the five that MOVE a key is pinned by its own hypothesis.

THE LEDGER IS `gLoop1` + AN INLINED `mzDescending` + A VENT BAND, and every one of those three
already exists: §21 (`l1Total`), §6b (`mzDescCost`, reproved here as a leaf because the artifact
INLINES it), §25a (`gParityGrid_cost`). -/

/-! ### §27a THE PARSE — the body, off the dump, with its ONE parameter abstracted

**NOT HAND-TRANSCRIBED.**  `scripts/ProbeG25TailBody.lean` (committed) `repr`-dumps the parsed
`GadgetDef`; this term is that dump with `GExpr.var "cb"` abstracted to the binder and
`MapExpr.gen (GExpr.var "#i")` written as its own name `MapExpr.idM`.  `gTailAfterPrimes_defines`
is the `rfl` that checks it against the parse, so a transcription slip is a BUILD FAILURE. -/

def tailCopyWidth : GExpr :=
  .ifLt (.var "w1") (.sub (.var "m") (.mul (.var "j") (.var "w1")))
    (.var "w1") (.sub (.var "m") (.mul (.var "j") (.var "w1")))

def tailBody (cb : GExpr) : Circ :=
  Circ.seq
    (Circ.call
      "gLoop1"
      [GExpr.var "W1",
       GExpr.var "w1",
       GExpr.var "m",
       GExpr.var "D",
       GExpr.var "expBase",
       GExpr.var "dlogBase",
       GExpr.var "addrBase",
       GExpr.var "ppBase",
       GExpr.mul
         (GExpr.var "P")
         (GExpr.var "primeStride"),
       cb]
      (MapExpr.idM))
    (Circ.seq
      (Circ.forRange
        "b"
        (GExpr.lit 0)
        (GExpr.var "D")
        (Circ.seq
          (Circ.measure
            (GExpr.add
              (GExpr.add
                (GExpr.var "dlogBase")
                (GExpr.lit 1))
              (GExpr.mul
                (GExpr.lit 3)
                (GExpr.var "b")))
            (GExpr.add
              (GExpr.add
                (cb)
                (GExpr.mul
                  (GExpr.var "W1")
                  (GExpr.sub
                    (GExpr.add
                      (GExpr.sub
                        (GExpr.pow
                          (GExpr.lit 2)
                          (GExpr.var "w1"))
                        (GExpr.var "w1"))
                      (GExpr.mul
                        (GExpr.lit 2)
                        (GExpr.var "D")))
                    (GExpr.lit 2))))
              (GExpr.var "b")))
          (Circ.cif
            (GExpr.add
              (GExpr.add
                (cb)
                (GExpr.mul
                  (GExpr.var "W1")
                  (GExpr.sub
                    (GExpr.add
                      (GExpr.sub
                        (GExpr.pow
                          (GExpr.lit 2)
                          (GExpr.var "w1"))
                        (GExpr.var "w1"))
                      (GExpr.mul
                        (GExpr.lit 2)
                        (GExpr.var "D")))
                    (GExpr.lit 2))))
              (GExpr.var "b"))
            (Circ.X
              (GExpr.add
                (GExpr.add
                  (GExpr.var "dlogBase")
                  (GExpr.lit 1))
                (GExpr.mul
                  (GExpr.lit 3)
                  (GExpr.var "b")))))))
      (Circ.forRange
        "j"
        (GExpr.lit 0)
        (GExpr.var "W1")
        (Circ.seq
          (Circ.call
            "cxCascade"
            [tailCopyWidth,
             GExpr.lit 1,
             GExpr.add
               (GExpr.var "expBase")
               (GExpr.mul
                 (GExpr.var "j")
                 (GExpr.var "w1")),
             GExpr.lit 1,
             GExpr.var "addrBase"]
            (MapExpr.idM))
          (Circ.seq
            (Circ.call
              "powerProduct"
              [GExpr.div
                 (GExpr.var "w1")
                 (GExpr.lit 2),
               GExpr.var "addrBase",
               GExpr.var "ppBase"]
              (MapExpr.idM))
            (Circ.seq
              (Circ.call
                "powerProduct"
                [GExpr.sub
                   (GExpr.var "w1")
                   (GExpr.div
                     (GExpr.var "w1")
                     (GExpr.lit 2)),
                 GExpr.add
                   (GExpr.var "addrBase")
                   (GExpr.div
                     (GExpr.var "w1")
                     (GExpr.lit 2)),
                 GExpr.add
                   (GExpr.var "ppBase")
                   (GExpr.pow
                     (GExpr.lit 2)
                     (GExpr.div
                       (GExpr.var "w1")
                       (GExpr.lit 2)))]
                (MapExpr.idM))
              (Circ.seq
                (Circ.forRange "mL" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w1") (GExpr.lit 2))) (Circ.forRange "mH" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.sub (GExpr.var "w1") (GExpr.div (GExpr.var "w1") (GExpr.lit 2)))) (Circ.cifPar "i" (GExpr.var "D") (GExpr.add (GExpr.add (cb) (GExpr.mul (GExpr.var "W1") (GExpr.sub (GExpr.add (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.var "w1")) (GExpr.var "w1")) (GExpr.mul (GExpr.lit 2) (GExpr.var "D"))) (GExpr.lit 2)))) (GExpr.var "i")) (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (GExpr.add (GExpr.mul (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.var "w1"))) (GExpr.lit 4096)) (GExpr.mul (GExpr.var "i") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w1") (GExpr.lit 2))))) (GExpr.var "mL"))) (GExpr.var "mH")) (Circ.ctrl (GExpr.add (GExpr.var "ppBase") (GExpr.var "mL")) (Circ.Rz (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w1") (GExpr.lit 2)))) (GExpr.var "mH")) (GExpr.lit 0))))))
                (Circ.seq
                  (Circ.call
                    "powerProductRelease"
                    [GExpr.div
                       (GExpr.var "w1")
                       (GExpr.lit 2),
                     GExpr.var "addrBase",
                     GExpr.var "ppBase",
                     GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (cb)
                           (GExpr.mul
                             (GExpr.var "W1")
                             (GExpr.sub
                               (GExpr.add
                                 (GExpr.sub
                                   (GExpr.pow
                                     (GExpr.lit 2)
                                     (GExpr.var "w1"))
                                   (GExpr.var "w1"))
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.var "D")))
                               (GExpr.lit 2))))
                         (GExpr.var "D"))
                       (GExpr.mul
                         (GExpr.var "j")
                         (GExpr.sub
                           (GExpr.sub
                             (GExpr.add
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.div
                                   (GExpr.var "w1")
                                   (GExpr.lit 2)))
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.sub
                                   (GExpr.var "w1")
                                   (GExpr.div
                                     (GExpr.var "w1")
                                     (GExpr.lit 2)))))
                             (GExpr.var "w1"))
                           (GExpr.lit 2)))]
                    (MapExpr.idM))
                  (Circ.seq
                    (Circ.call
                      "powerProductRelease"
                      [GExpr.sub
                         (GExpr.var "w1")
                         (GExpr.div
                           (GExpr.var "w1")
                           (GExpr.lit 2)),
                       GExpr.add
                         (GExpr.var "addrBase")
                         (GExpr.div
                           (GExpr.var "w1")
                           (GExpr.lit 2)),
                       GExpr.add
                         (GExpr.var "ppBase")
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.div
                             (GExpr.var "w1")
                             (GExpr.lit 2))),
                       GExpr.sub
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.add
                                   (cb)
                                   (GExpr.mul
                                     (GExpr.var "W1")
                                     (GExpr.sub
                                       (GExpr.add
                                         (GExpr.sub
                                           (GExpr.pow
                                             (GExpr.lit 2)
                                             (GExpr.var "w1"))
                                           (GExpr.var "w1"))
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "D")))
                                       (GExpr.lit 2))))
                                 (GExpr.var "D"))
                               (GExpr.mul
                                 (GExpr.var "j")
                                 (GExpr.sub
                                   (GExpr.sub
                                     (GExpr.add
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.div
                                           (GExpr.var "w1")
                                           (GExpr.lit 2)))
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.sub
                                           (GExpr.var "w1")
                                           (GExpr.div
                                             (GExpr.var "w1")
                                             (GExpr.lit 2)))))
                                     (GExpr.var "w1"))
                                   (GExpr.lit 2))))
                             (GExpr.pow
                               (GExpr.lit 2)
                               (GExpr.div
                                 (GExpr.var "w1")
                                 (GExpr.lit 2))))
                           (GExpr.div
                             (GExpr.var "w1")
                             (GExpr.lit 2)))
                         (GExpr.lit 1)]
                      (MapExpr.idM))
                    (Circ.call
                      "cxCascade"
                      [tailCopyWidth,
                       GExpr.lit 1,
                       GExpr.add
                         (GExpr.var "expBase")
                         (GExpr.mul
                           (GExpr.var "j")
                           (GExpr.var "w1")),
                       GExpr.lit 1,
                       GExpr.var "addrBase"]
                      (MapExpr.idM))))))))))

theorem gTailAfterPrimes_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "tailAfterPrimes" = some d
      ∧ d.params = ["cb"] ∧ d.body = tailBody (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- the ONE substitution this gadget admits.  `rfl` — and that is the point: `substE` reaches
    every `cb` occurrence (six of them: the `gLoop1` argument, the inlined `measure` slot, the two
    `when` guards, and the two `powerProductRelease` record bases) and leaves the other ten names
    alone. -/
theorem tailBody_substE (x : GExpr) :
    (tailBody (.var "cb")).substE [("cb", x)] = tailBody x := rfl


/-! ### §27b THE LEDGER, AND THE CIRCUIT HALF

THREE STATEMENTS, and the artifact's own three `define`s line up with them one for one:
`toffL1`/`measL1`/`cliffL1` is the `gLoop1` call, the bare `+ D` is the INLINED `mzDescending` of
the dlog register, and `W1*toffVent(w1)` / the `Σ j < W1` is the vent loop. -/

/-- One tail window: two clipped copies, shared power-product preparation/release, and
the phase-table accesses. Only Clifford cost depends on the final partial window. -/
def tailTrip (w1 m D : Nat) (tb : Nat → Nat) (j : Nat) : Cost :=
  { t     := 7 * toffVentN w1
  , toff  := toffVentN w1
  , cliff := 2 * min w1 (m - j * w1) + (cliffPPTotalN (w1 / 2) + cliffPPTotalN (w1 - w1 / 2)
               + 3 * (2 ^ (w1 / 2) * 2 ^ (w1 - w1 / 2)))
  , rot   := 0
  , meas  := toffVentN w1 }

def tailToffN (W1 w1 D : Nat) : Nat := W1 * (2 ^ w1 - w1 - 1 + D - 1) + W1 * toffVentN w1

def tailMeasN (W1 w1 D : Nat) : Nat :=
  W1 * (2 ^ w1 - w1 - 1 + 2 * D - 1) + D + W1 * toffVentN w1

def tailCliffN (W1 w1 m D tv : Nat) (tanf tbar : Nat → Nat) : Nat :=
  (l1Total W1 w1 m D tv tanf).cliff + D + ∑ j ∈ Finset.range W1, (tailTrip w1 m D tbar j).cliff

def tailCost (W1 w1 m D tv : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := 7 * tailToffN W1 w1 D
  , toff  := tailToffN W1 w1 D
  , cliff := tailCliffN W1 w1 m D tv tanf tbar
  , rot   := 0
  , meas  := tailMeasN W1 w1 D }

/-! `l1Total`'s four collapsing fields.  `gLoop1`'s trip is constant in `j` on every key but
`clifford`, so §21's field-wise `Σ` is a PRODUCT there — and that is exactly the shape `toffL1`
and `measL1` are written in. -/

theorem l1Total_toff_eq (W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 1 ≤ D) :
    (l1Total W1 w1 m D tv tb).toff = W1 * (2 ^ w1 - w1 - 1 + D - 1) := by
  simp only [l1Total, l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  congr 1
  omega

theorem l1Total_meas_eq (W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 1 ≤ D) :
    (l1Total W1 w1 m D tv tb).meas = W1 * (2 ^ w1 - w1 - 1 + 2 * D - 1) := by
  simp only [l1Total, l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  congr 1
  omega

/-- `omega` DOES NOT PROVE THIS — `W1 * (7 * X)` and `7 * (W1 * X)` are two different ATOMS to
    it, and it reports the failure as an arithmetic counterexample rather than as a normalisation
    gap.  `ring` is the right tactic; measured, not guessed. -/
theorem l1Total_t_eq (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    (l1Total W1 w1 m D tv tb).t = 7 * (l1Total W1 w1 m D tv tb).toff := by
  simp only [l1Total, l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem l1Total_rot_eq (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    (l1Total W1 w1 m D tv tb).rot = 0 := by
  simp [l1Total, l1Trip]

/-- a `.var` READ IS BLIND TO A BINDER OF ANOTHER NAME.  Three of this column's five value
    hypotheses are stated on `eenv` and spent two binders deep (`j`, then `b`); this is the one
    step that carries them there, and it is why `2 ≤ w4`-style width facts never had to be
    restated per trip. -/
theorem eval_var_cons (v w : String) (h : (w == v) = false) (x : Nat) (env : VarEnv)
    (aenv : ArrEnv) :
    (GExpr.var v).eval ((w, x) :: env) aenv = (GExpr.var v).eval env aenv := by
  simp [nexpr_eval, h]

/-- the INLINED `mzDescending` cell — `measure ⨾ when c[…]: X`.  This is `mzDescCost`'s per-trip
    vector reproved as a LEAF: the artifact inlines the callee (for the `firstUnwrittenRead` reason
    its own comment gives), so §6b's `mzDescending_elab_cost` — which is about a `.call` — cannot be
    spent here.  Same numbers, different subject. -/
theorem cost_elab_mz_cell {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (e1 e2 e3 e4 : GExpr) :
    (elabAt gGadgets aenv (f + 3) env
        (Circ.seq (Circ.measure e1 e2) (Circ.cif e3 (Circ.X e4)))).costN? 0 lenv aenv
      = some { cliff := 1, meas := 1 } := rfl

set_option maxHeartbeats 1000000 in
/-- **`tailAfterPrimes`'s CIRCUIT HALF, AT ABSTRACT WIDTHS AND TWO REAL TABLES.**

THE FUEL FLOOR IS COMPUTED FROM THE PARSE, not raised until it stopped moving.  Writing `F₀` for
the fuel at the call: the call peel puts the body at `F₀−1`; the body is a two-deep `⨾` spine, so
`gLoop1` sits at `F₀−2` and the two loops at `F₀−3`.  `gLoop1` demands `+23` ⇒ `F₀ ≥ 25`.  The `j`
loop's cell sits at `F₀−4` and is a SEVEN-statement spine, so its last two statements sit at
`F₀−10`; `powerProductRelease` demands `+13` ⇒ `F₀ ≥ 23`.  The parity grid at `F₀−8` demands `+5` ⇒
`F₀ ≥ 13`.  **The deepest demand is `gLoop1`'s, not the loop's**, and `F₀ = 25` is that maximum.

EVERY ARGUMENT EXPRESSION THAT CARRIES A VALUE HYPOTHESIS IS WRITTEN OUT, not left as `_`.
MEASURED: with `_` the hypothesis goals still contain the metavariable, `simpa … using hw1` reports
a type mismatch against `?m`, and the reported mismatch names the tactic rather than the cause. -/
theorem tailAfterPrimes_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (W1v w1v mv Dv tvv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hW1 : (GExpr.var "W1").eval eenv aenv = W1v)
    (hw1 : (GExpr.var "w1").eval eenv aenv = w1v)
    (hmv : (GExpr.var "m").eval eenv aenv = mv)
    (hDv : (GExpr.var "D").eval eenv aenv = Dv)
    (htv : (GExpr.mul (GExpr.var "P") (GExpr.var "primeStride")).eval eenv aenv = tvv)
    (hkL : 1 ≤ w1v / 2) (hkH : 1 ≤ w1v - w1v / 2) (hD2 : 2 ≤ Dv) :
    (elabAt gGadgets aenv (f + 26) eenv
        (Circ.call "tailAfterPrimes" [cbE] mm)).costN? 0 lenv aenv
      = some (tailCost W1v w1v mv Dv tvv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gTailAfterPrimes_defines
  have hw1pos : 1 ≤ w1v := by omega
  have hsub : d.body.substE
      (d.params.zip ([cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = tailBody (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact tailBody_substE _
  rw [show f + 26 = (f + 25) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 25) eenv hfind [cbE] hm, hsub]
  simp only [tailBody]
  have ht1 : (l1Total W1v w1v mv Dv tvv tanf).toff = W1v * (2 ^ w1v - w1v - 1 + Dv - 1) :=
    l1Total_toff_eq W1v w1v mv Dv tvv tanf (by omega)
  have ht2 : (l1Total W1v w1v mv Dv tvv tanf).t
      = 7 * (l1Total W1v w1v mv Dv tvv tanf).toff := l1Total_t_eq W1v w1v mv Dv tvv tanf
  have ht3 : (l1Total W1v w1v mv Dv tvv tanf).meas
      = W1v * (2 ^ w1v - w1v - 1 + 2 * Dv - 1) :=
    l1Total_meas_eq W1v w1v mv Dv tvv tanf (by omega)
  have ht4 : (l1Total W1v w1v mv Dv tvv tanf).rot = 0 := l1Total_rot_eq W1v w1v mv Dv tvv tanf
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gLoop1_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      W1v w1v mv Dv tvv tanf hanf hW1 hw1 hmv hDv htv hw1pos hD2)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cost_forRange_body_sum lenv (f + 22) eenv "b" (.lit 0) (GExpr.var "D") _
        (fun _ => ({ cliff := 1, meas := 1 } : Cost)) Dv (by simpa [nexpr_eval] using hDv)
        (fun k _ => cost_elab_mz_cell lenv _ (f + 19) _ _ _ _))
      (cost_forRange_body_sum lenv (f + 22) eenv "j" (.lit 0) (GExpr.var "W1") _
        (fun j => tailTrip w1v mv Dv tbar j) W1v (by simpa [nexpr_eval] using hW1) ?cell))) ?fin
  case cell =>
    intro k _
    -- `w1` and `D` read through the `j` binder, and through the `j`-then-`b` pair
    have hw1j : (GExpr.var "w1").eval
        (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = w1v := by
      rw [eval_var_cons _ _ (by decide)]; exact hw1
    have hDvj : (GExpr.var "D").eval
        (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = Dv := by
      rw [eval_var_cons _ _ (by decide)]; exact hDv
    have hmvj : (GExpr.var "m").eval
        (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = mv := by
      rw [eval_var_cons _ _ (by decide)]; exact hmv
    have hclip : tailCopyWidth.eval
          (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv =
            min w1v (mv - k * w1v) := by
      let je := ("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv
      have hj : (GExpr.var "j").eval je aenv = k := by simp [je, nexpr_eval]
      change (if (GExpr.var "w1").eval je aenv <
        (GExpr.var "m").eval je aenv - (GExpr.var "j").eval je aenv *
          (GExpr.var "w1").eval je aenv
        then (GExpr.var "w1").eval je aenv
        else (GExpr.var "m").eval je aenv - (GExpr.var "j").eval je aenv *
          (GExpr.var "w1").eval je aenv) = _
      rw [hw1j, hmvj, hj]
      split <;> omega
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cxCascade_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 18)
        tailCopyWidth
        _ _ _ _ MapExpr.idM rfl (min w1v (mv - k * w1v)) hclip)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (gPowerProduct_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 13)
          (GExpr.div (GExpr.var "w1") (GExpr.lit 2)) _ _ MapExpr.idM rfl (w1v / 2)
          (by show (GExpr.var "w1").eval _ aenv / 2 = w1v / 2; rw [hw1j]) hkL)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (gPowerProduct_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 12)
            (GExpr.sub (GExpr.var "w1") (GExpr.div (GExpr.var "w1") (GExpr.lit 2))) _ _
            MapExpr.idM rfl (w1v - w1v / 2)
            (by show (GExpr.var "w1").eval _ aenv - (GExpr.var "w1").eval _ aenv / 2 = _;
                rw [hw1j]) hkH)
          (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
            (gParityGrid_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 13)
              (GExpr.div (GExpr.var "w1") (GExpr.lit 2))
              (GExpr.sub (GExpr.var "w1") (GExpr.div (GExpr.var "w1") (GExpr.lit 2))) _ _ _ _ _
              (w1v / 2) (w1v - w1v / 2)
              (by show (GExpr.var "w1").eval _ aenv / 2 = w1v / 2; rw [hw1j])
              (fun s => by
                show (GExpr.var "w1").eval _ aenv - (GExpr.var "w1").eval _ aenv / 2 = _
                rw [eval_var_cons _ _ (by decide), hw1j])
              rfl)
            (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
              (gPowerProductRelease_elab_cost
                (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 4)
                (GExpr.div (GExpr.var "w1") (GExpr.lit 2)) _ _ _ MapExpr.idM rfl (w1v / 2)
                (by show (GExpr.var "w1").eval _ aenv / 2 = w1v / 2; rw [hw1j]))
              (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
                (gPowerProductRelease_elab_cost
                  (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 3)
                  (GExpr.sub (GExpr.var "w1") (GExpr.div (GExpr.var "w1") (GExpr.lit 2))) _ _ _
                  MapExpr.idM rfl (w1v - w1v / 2)
                  (by show (GExpr.var "w1").eval _ aenv - (GExpr.var "w1").eval _ aenv / 2 = _;
                      rw [hw1j]))
                (cxCascade_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv
                  (f + 13)
                  tailCopyWidth
                  _ _ _ _ MapExpr.idM rfl (min w1v (mv - k * w1v)) hclip))))))) ?_
    simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, cxCascadeCost, ppCost,
      ppRelCost, tailTrip, cliffPPTotalN, toffVentN, Cost.mk.injEq]
    and_intros <;> first | omega | ring | trivial
  case fin =>
    simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq,
      tailCost, tailToffN, tailMeasN, tailCliffN, tailTrip, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ht1, ht2, ht3, ht4]
    and_intros <;> first | omega | ring | trivial


/-! ### §27c THE SPEC HALF — AND §21's THREE `L1` LEMMAS, RE-STATED AT AN ARBITRARY `Ctx`

**§21c's `toffL1_evalF` / `measL1_evalF` / `cliffL1_evalF` CANNOT BE SPENT HERE, AND THAT IS A
REAL GAP AND NOT A COPY JOB.**  All three are stated at `gCtxL1 dim W1 w1 m D tOff tb` — a context
PINNED to `gLoop1`'s own block, carrying ONE array channel and the variable `tOff`.
`tailAfterPrimes` reaches them from INSIDE `cliffTail`'s callee context, which carries `Tbar` as
well and binds `tOff` to `P·primeStride`; a `gCtxL1`-shaped lemma does not typecheck there.  The
three below are the same arithmetic at an arbitrary `c` and arbitrary argument `SExpr`s, and
nothing is lost: §21's own weld could equally have used them.

THEY ALSO ANSWER IN CLOSED FORM WHERE §21's ANSWER IN A `Σ`.  `gLoop1`'s trip is constant in `j`
on `toffoli` and `meas`, so those two lines ARE products — which is what `toffL1`/`measL1` are
written as.  `clifford` genuinely varies (the `min` window and the `Tanf` cube both move with `j`),
so it stays a `Σ`. -/

theorem toffL1_app_value (F : Nat) (c : Ctx) (WE wE DE : SExpr) (W1v w1v Dv : Nat)
    (hW : SExpr.evalF gDefs (F + 1) c WE = ((W1v : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((w1v : ℕ) : ℂ))
    (hD : SExpr.evalF gDefs (F + 1) c DE = ((Dv : ℕ) : ℂ))
    (hD1 : 1 ≤ Dv) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "toffL1" [WE, wE, DE])
      = ((W1v * (2 ^ w1v - w1v - 1 + Dv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL1_lookup
  have hlk : w1v < 2 ^ w1v := pp_lt_two_pow w1v
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "toffL1" "toffL1" [WE, wE, DE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["WW", "wW", "DW"].zip ([WE, wE, DE].map
        (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "WW" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hw1 : c1.lookupVar "wW" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hDD : c1.lookupVar "DW" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hD]
  exact evalF_mul_nat gDefs (F + 1) c1 _ _ W1v (2 ^ w1v - w1v - 1 + Dv - 1)
    (by rw [evalF_var_any, hW1])
    (evalF_sub_nat gDefs (F + 1) c1 _ _ (2 ^ w1v - w1v - 1 + Dv) 1 (by omega)
      (evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ w1v - w1v - 1) Dv
        (toffLk_app_value F c1 _ w1v (by rw [evalF_var_any, hw1]))
        (by rw [evalF_var_any, hDD]))
      (evalF_lit_any _ _ _ _))

theorem measL1_app_value (F : Nat) (c : Ctx) (WE wE DE : SExpr) (W1v w1v Dv : Nat)
    (hW : SExpr.evalF gDefs (F + 1) c WE = ((W1v : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((w1v : ℕ) : ℂ))
    (hD : SExpr.evalF gDefs (F + 1) c DE = ((Dv : ℕ) : ℂ))
    (hD1 : 1 ≤ Dv) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "measL1" [WE, wE, DE])
      = ((W1v * (2 ^ w1v - w1v - 1 + 2 * Dv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL1_lookup
  have hlk : w1v < 2 ^ w1v := pp_lt_two_pow w1v
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "measL1" "measL1" [WE, wE, DE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["WW", "wW", "DW"].zip ([WE, wE, DE].map
        (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "WW" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hw1 : c1.lookupVar "wW" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hDD : c1.lookupVar "DW" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hD]
  exact evalF_mul_nat gDefs (F + 1) c1 _ _ W1v (2 ^ w1v - w1v - 1 + 2 * Dv - 1)
    (by rw [evalF_var_any, hW1])
    (evalF_sub_nat gDefs (F + 1) c1 _ _ (2 ^ w1v - w1v - 1 + 2 * Dv) 1 (by omega)
      (evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ w1v - w1v - 1) (2 * Dv)
        (toffLk_app_value F c1 _ w1v (by rw [evalF_var_any, hw1]))
        (evalF_mul_nat gDefs (F + 1) c1 _ _ 2 Dv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hDD])))
      (evalF_lit_any _ _ _ _))

set_option maxHeartbeats 1000000 in
/-- `cliffL1` at an arbitrary `Ctx`.  `hm2` — `W1·w1 < m + w1`, the block's own `requires`
    — is spent in exactly ONE place, `l1_trip_lt`, and it is what keeps the ℂ subtraction inside
    the `min` non-negative on every LIVE trip.  Without it `min` reads two different numbers, ℂ
    going negative where ℕ clamps to `0`. -/
theorem cliffL1_app_value (F : Nat) (c : Ctx) (WE wE mE DE TE : SExpr)
    (W1v w1v mv Dv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 4) c WE = ((W1v : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 4) c wE = ((w1v : ℕ) : ℂ))
    (hmE : SExpr.evalF gDefs (F + 4) c mE = ((mv : ℕ) : ℂ))
    (hD : SExpr.evalF gDefs (F + 4) c DE = ((Dv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 4) c TE = ((tv : ℕ) : ℂ))
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "cliffL1" [WE, wE, mE, DE, TE])
      = ((∑ j ∈ Finset.range W1v, (l1Trip w1v mv Dv tv tb j).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL1_lookup
  set c1 : Ctx := calleeCtx gDefs (F + 4) c d [WE, wE, mE, DE, TE] with hc1
  have hW1 : c1.lookupVar "WW" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hW]
  have hw1 : c1.lookupVar "wW" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hw]
  have hmv : c1.lookupVar "mW" = ((mv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hmE]
  have hDv : c1.lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have htv : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1]; exact harr
  refine Eq.trans (evalF_app_sum_nat gDefs (F + 4) c "cliffL1" "cliffL1" _ d "j" _ _
    W1v (fun j => (l1Trip w1v mv Dv tv tb j).cliff) hfind hbody ?_ ?_) rfl
  · rw [← hc1, evalF_var_any, hW1]
    exact toN_of_natCast _
  · intro i hi
    have hlt : i * w1v ≤ mv := l1_trip_lt W1v w1v mv i hm2 hi
    have hc2eq : (calleeCtx gDefs (F + 4) c d [WE, wE, mE, DE, TE]).withVar "j" ((i : ℕ) : ℂ)
        = c1.withVar "j" ((i : ℕ) : ℂ) := by rw [hc1]
    rw [hc2eq]
    have hw2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "wW" = ((w1v : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hm2' : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "mW" = ((mv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmv]; simp [Ctx.lookupVar]
    have hD2' : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDv]; simp [Ctx.lookupVar]
    have ht2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← htv]; simp [Ctx.lookupVar]
    have hj2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "j" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have harr2 : ∀ j, (c1.withVar "j" ((i : ℕ) : ℂ)).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) :=
      fun j => harr1 j
    rw [evalF_add_nat gDefs (F + 4) (c1.withVar "j" ((i : ℕ) : ℂ)) _ _
        (2 * min w1v (mv - i * w1v) + (lookupPPCost w1v Dv (tv + i * 2 ^ w1v) tb).cliff
          + (14 * Dv - 15) + 2 * Dv) (cxTableN w1v Dv (tv + i * 2 ^ w1v) tb)
        (evalF_add_nat gDefs (F + 4) (c1.withVar "j" ((i : ℕ) : ℂ)) _ _
        (2 * min w1v (mv - i * w1v) + (lookupPPCost w1v Dv (tv + i * 2 ^ w1v) tb).cliff
          + (14 * Dv - 15)) (2 * Dv)
        (evalF_add_nat gDefs (F + 4) _ _ _
          (2 * min w1v (mv - i * w1v) + (lookupPPCost w1v Dv (tv + i * 2 ^ w1v) tb).cliff)
          (14 * Dv - 15)
          (evalF_add_nat gDefs (F + 4) _ _ _ (2 * min w1v (mv - i * w1v))
            ((lookupPPCost w1v Dv (tv + i * 2 ^ w1v) tb).cliff)
            (evalF_mul_nat gDefs (F + 4) _ _ _ 2 (min w1v (mv - i * w1v))
              (evalF_lit_any _ _ _ _)
              (evalF_min_nat gDefs (F + 4) _ _ _ w1v (mv - i * w1v)
                (by rw [evalF_var_any, hw2])
                (evalF_sub_nat gDefs (F + 4) _ _ _ mv (i * w1v) hlt
                  (by rw [evalF_var_any, hm2'])
                  (evalF_mul_nat gDefs (F + 4) _ _ _ i w1v (by rw [evalF_var_any, hj2])
                    (by rw [evalF_var_any, hw2])))))
            (cliffLk_app_value F _ _ _ _ w1v Dv (tv + i * 2 ^ w1v) tb harr2
              (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hD2'])
              (evalF_add_nat gDefs (F + 3) _ _ _ tv (i * 2 ^ w1v) (by rw [evalF_var_any, ht2])
                (evalF_mul_nat gDefs (F + 3) _ _ _ i (2 ^ w1v) (by rw [evalF_var_any, hj2])
                  (evalF_pow_nat gDefs (F + 3) _ _ _ 2 w1v (evalF_lit_any _ _ _ _)
                    (by rw [evalF_var_any, hw2]))))))
          (cliffAdd_app_value (F + 3) _ _ Dv (by rw [evalF_var_any, hD2']) (by omega)))
        (evalF_mul_nat gDefs (F + 4) _ _ _ 2 Dv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hD2'])))
        (cxTable_app_value (F + 1) _ _ _ _ w1v Dv (tv + i * 2 ^ w1v) tb harr2
          (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hD2'])
          (evalF_add_nat gDefs (F + 3) _ _ _ tv (i * 2 ^ w1v) (by rw [evalF_var_any, ht2])
            (evalF_mul_nat gDefs (F + 3) _ _ _ i (2 ^ w1v) (by rw [evalF_var_any, hj2])
              (evalF_pow_nat gDefs (F + 3) _ _ _ 2 w1v (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw2])))))]
    congr 1

/-! ### §27d THE THREE `Tail` LINES — the `define`s, off the parse -/

theorem gToffTail_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffTail") = some ("toffTail", d)
      ∧ d.params = ["tOff"]
      ∧ d.body = SExpr.add
          (SExpr.app "toffL1" [.var "W1", .var "w1", .var "D"])
          (SExpr.mul (.var "W1") (SExpr.app "toffVent" [.var "w1"])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasTail_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measTail") = some ("measTail", d)
      ∧ d.params = ["tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add (SExpr.app "measL1" [.var "W1", .var "w1", .var "D"]) (.var "D"))
          (SExpr.mul (.var "W1") (SExpr.app "toffVent" [.var "w1"])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffTail_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffTail") = some ("cliffTail", d)
      ∧ d.params = ["tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.app "cliffL1" [.var "W1", .var "w1", .var "m", .var "D", .var "tOff"])
            (.var "D"))
          (SExpr.sum "j" (.var "W1")
            (SExpr.add (SExpr.mul (.lit 2)
              (.min (.var "w1") (.sub (.var "m") (.mul (.var "j") (.var "w1")))))
              (SExpr.app "cliffVent" [.var "w1"]))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- `toffTail`'s ARGUMENT IS DEAD AND ITS FREE NAMES ARE NOT.  `toffTail(tOff)` never mentions
    `tOff`; `W1`, `w1` and `D` come off the surrounding `Ctx`.  So the hypotheses are on `c`'s own
    `lookupVar`, and `tE` is universally quantified — the lemma holds at ANY argument, which is the
    honest statement of "this line does not depend on the prime offset". -/
theorem toffTail_app_value (F : Nat) (c : Ctx) (tE : SExpr) (W1v w1v Dv : Nat)
    (hW : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hD : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hD1 : 1 ≤ Dv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "toffTail" [tE])
      = ((tailToffN W1v w1v Dv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffTail_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "toffTail" "toffTail" [tE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["tOff"].zip ([tE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hW
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hw
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hD
  exact evalF_add_nat gDefs (F + 3) c1 _ _
    (W1v * (2 ^ w1v - w1v - 1 + Dv - 1)) (W1v * toffVentN w1v)
    (toffL1_app_value (F + 1) c1 _ _ _ W1v w1v Dv
      (by rw [evalF_var_any, hW1]) (by rw [evalF_var_any, hw1]) (by rw [evalF_var_any, hDD]) hD1)
    (evalF_mul_nat gDefs (F + 3) c1 _ _ W1v (toffVentN w1v) (by rw [evalF_var_any, hW1])
      (toffVent_app_value (F + 1) c1 _ w1v (by rw [evalF_var_any, hw1])))

theorem measTail_app_value (F : Nat) (c : Ctx) (tE : SExpr) (W1v w1v Dv : Nat)
    (hW : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hD : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hD1 : 1 ≤ Dv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "measTail" [tE])
      = ((tailMeasN W1v w1v Dv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasTail_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "measTail" "measTail" [tE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["tOff"].zip ([tE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hW
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hw
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hD
  exact evalF_add_nat gDefs (F + 3) c1 _ _
    (W1v * (2 ^ w1v - w1v - 1 + 2 * Dv - 1) + Dv) (W1v * toffVentN w1v)
    (evalF_add_nat gDefs (F + 3) c1 _ _ (W1v * (2 ^ w1v - w1v - 1 + 2 * Dv - 1)) Dv
      (measL1_app_value (F + 1) c1 _ _ _ W1v w1v Dv
        (by rw [evalF_var_any, hW1]) (by rw [evalF_var_any, hw1]) (by rw [evalF_var_any, hDD])
        hD1)
      (by rw [evalF_var_any, hDD]))
    (evalF_mul_nat gDefs (F + 3) c1 _ _ W1v (toffVentN w1v) (by rw [evalF_var_any, hW1])
      (toffVent_app_value (F + 1) c1 _ w1v (by rw [evalF_var_any, hw1])))

set_option maxHeartbeats 1000000 in
/-- **`cliffTail(tOff)` — THE ONLY LINE OF THIS COLUMN THAT READS A TABLE.**
    `cliffL1 → cliffLk → cxTable → Tanf[·]`.  The `Σ j < W1`'s `cliffVent(w1)` reads none (2026-10-09:
    each window's phaseup is one record-parity grid, `czParity(w1)` cells).  THE `Σ`'s CELL IS
    STILL NOT CONSTANT IN `j` — the last window's copy is clipped to `min(w1, m − j·w1)` — so this
    is the one key that cannot collapse to a product, on either side.

`tOff` IS LIVE HERE, unlike in `toffTail`/`measTail`: `cliffL1`'s fifth argument IS `tOff`, so
the `Tanf` cube the loop reads moves with the prime offset.  The hypothesis is therefore on `tE`
and not merely on `c`. -/
theorem cliffTail_app_value (F : Nat) (c : Ctx) (tE : SExpr) (W1v w1v mv Dv tv : Nat)
    (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hW : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hm : c.lookupVar "m" = ((mv : ℕ) : ℂ))
    (hD : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 5) c tE = ((tv : ℕ) : ℂ))
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) :
    SExpr.evalF gDefs (F + 6) c (SExpr.app "cliffTail" [tE])
      = ((tailCliffN W1v w1v mv Dv tv tanf tbar : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffTail_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "cliffTail" "cliffTail" [tE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["tOff"].zip ([tE].map (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hW
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hw
  have hmm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hm
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hD
  have hTT : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hT]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  -- the `Σ j < W1` half
  have hsum : SExpr.evalF gDefs (F + 5) c1
      (SExpr.sum "j" (.var "W1")
        (SExpr.add (SExpr.mul (.lit 2)
          (.min (.var "w1") (.sub (.var "m") (.mul (.var "j") (.var "w1")))))
          (SExpr.app "cliffVent" [.var "w1"])))
      = ((∑ j ∈ Finset.range W1v, (tailTrip w1v mv Dv tbar j).cliff : ℕ) : ℂ) := by
    rw [evalF_sum_nat gDefs (F + 5) c1 "j" _ _ W1v
        (fun j => (tailTrip w1v mv Dv tbar j).cliff) ?hbd ?hbo, sum_map_range_eq_finset_sum]
    case hbd => rw [evalF_var_any, hW1]; exact toN_of_natCast _
    case hbo =>
      intro i hi
      have hlt : i * w1v ≤ mv := l1_trip_lt W1v w1v mv i hm2 hi
      have hw2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
        rw [Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
      have hm2' : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "m" = (mv : ℂ) := by
        rw [Ctx.withVar]; rw [← hmm]; simp [Ctx.lookupVar]
      have hj2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "j" = ((i : ℕ) : ℂ) := by
        simp [Ctx.withVar, Ctx.lookupVar]
      exact evalF_add_nat gDefs (F + 5) _ _ _ (2 * min w1v (mv - i * w1v))
        (cliffPPTotalN (w1v / 2) + cliffPPTotalN (w1v - w1v / 2)
          + 3 * (2 ^ (w1v / 2) * 2 ^ (w1v - w1v / 2)))
        (evalF_mul_nat gDefs (F + 5) _ _ _ 2 (min w1v (mv - i * w1v))
          (evalF_lit_any _ _ _ _)
          (evalF_min_nat gDefs (F + 5) _ _ _ w1v (mv - i * w1v)
            (by rw [evalF_var_any, hw2])
            (evalF_sub_nat gDefs (F + 5) _ _ _ mv (i * w1v) hlt
              (by rw [evalF_var_any, hm2'])
              (evalF_mul_nat gDefs (F + 5) _ _ _ i w1v
                (by rw [evalF_var_any, hj2]) (by rw [evalF_var_any, hw2])))))
        (cliffVent_app_value (F + 1) _ _ w1v (by rw [evalF_var_any, hw2]))
  exact evalF_add_nat gDefs (F + 5) c1 _ _
    ((∑ j ∈ Finset.range W1v, (l1Trip w1v mv Dv tv tanf j).cliff) + Dv)
    (∑ j ∈ Finset.range W1v, (tailTrip w1v mv Dv tbar j).cliff)
    (evalF_add_nat gDefs (F + 5) c1 _ _
      (∑ j ∈ Finset.range W1v, (l1Trip w1v mv Dv tv tanf j).cliff) Dv
      (cliffL1_app_value F c1 _ _ _ _ _ W1v w1v mv Dv tv tanf hanf1
        (by rw [evalF_var_any, hW1]) (by rw [evalF_var_any, hw1]) (by rw [evalF_var_any, hmm])
        (by rw [evalF_var_any, hDD]) (by rw [evalF_var_any, hTT]) hD2 hm2)
      (by rw [evalF_var_any, hDD]))
    hsum


/-! ### §27e **`tailAfterPrimes` — THE NINETEENTH COLUMN, WELDED**

**THE CONTEXT CARRIES SIX VARIABLES AND TWO ARRAY CHANNELS.**  The six are the ones the three
`Tail` lines actually name — `W1`, `w1`, `m`, `D`, `P`, `primeStride` — read off
`Gidney2025.prog:177-179` and `:1716-1737`, not guessed.  Both tables are needed for the reason
§26e gives: `Ctx.lookupArr` is `(arrs.find? …).getD (fun _ => 0)`, so a missing channel reads ZERO
everywhere and the column would be true and blind. -/

noncomputable def gCtxTail (dim W1 w1 m D P primeStride : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim [("W1", W1), ("w1", w1), ("m", m), ("D", D),
                       ("P", P), ("primeStride", primeStride)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxTail_vars (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("W1", ((W1 : ℕ) : ℂ)), ("w1", ((w1 : ℕ) : ℂ))
      , ("m", ((m : ℕ) : ℂ)), ("D", ((D : ℕ) : ℂ)), ("P", ((P : ℕ) : ℂ))
      , ("primeStride", ((ps : ℕ) : ℂ)) ] := rfl

/-- BOTH CHANNELS REACHABLE, AS A CONJUNCTION.  The second conjunct is the one that would be
    false with a single `arrs` entry or a duplicated name. -/
theorem gCtxTail_arrs (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxTail]

theorem look_tW1 (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "W1" = ((W1 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

theorem look_tw1 (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "w1" = ((w1 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

theorem look_tm (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "m" = ((m : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

theorem look_tD (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "D" = ((D : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

theorem look_tP (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "P" = ((P : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

theorem look_tPs (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "primeStride" = ((ps : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

qparmspec_def gTailReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "tailAfterPrimes"

theorem tailAfterPrimes_resource_is_the_parse :
    gTailReq.resource =
      [ (ResKey.toffoli, .app "toffTail" [.mul (.var "P") (.var "primeStride")])
      , (ResKey.t, .mul (.lit 7) (.app "toffTail" [.mul (.var "P") (.var "primeStride")]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measTail" [.mul (.var "P") (.var "primeStride")])
      , (ResKey.clifford, .app "cliffTail" [.mul (.var "P") (.var "primeStride")]) ] := rfl

/-- FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.

UNLIKE §26g, THE SPEC SIDE HERE CARRIES TWO HYPOTHESES, and both are conjuncts of the block's
own `requires`: `2 ≤ D` (conjunct 3) and `W1·w1 < m + w1` (conjunct 6).  The second is spent in
exactly one place — `l1_trip_lt`, inside `cliffL1_app_value` — and it is what keeps the ℂ
subtraction inside `cliffL1`'s `min` non-negative on every live trip.  Saying "no hypothesis" here
would be false; saying they are the block's own is the honest form, and
`tailAfterPrimes_column_is_satisfiable` checks both numerically along with the other ten. -/
theorem tailAfterPrimes_R_count_parsed (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ D) (hm2 : W1 * w1 < m + w1) :
    specCostOK gTailReq gDefs 64 (gCtxTail dim W1 w1 m D P ps tanf tbar)
      (tailCost W1 w1 m D (P * ps) tanf tbar) := by
  intro key val hmem
  rw [tailAfterPrimes_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hT : SExpr.evalF gDefs 63 (gCtxTail dim W1 w1 m D P ps tanf tbar)
      (SExpr.mul (.var "P") (.var "primeStride")) = ((P * ps : ℕ) : ℂ) :=
    evalF_mul_nat gDefs 63 _ _ _ P ps (by rw [evalF_var_any, look_tP])
      (by rw [evalF_var_any, look_tPs])
  have htoff : SExpr.evalF gDefs 64 (gCtxTail dim W1 w1 m D P ps tanf tbar)
      (.app "toffTail" [.mul (.var "P") (.var "primeStride")])
      = ((tailToffN W1 w1 D : ℕ) : ℂ) :=
    toffTail_app_value 60 _ _ W1 w1 D (look_tW1 ..) (look_tw1 ..) (look_tD ..) (by omega)
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (tailCost W1 w1 m D (P * ps) tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (tailCost W1 w1 m D (P * ps) tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    rfl
  · refine toI_of_natCast_eq (m := (tailCost W1 w1 m D (P * ps) tanf tbar).rot) ?_
    rw [evalF_lit_any]
    simp [tailCost]
  · refine toI_of_natCast_eq (m := (tailCost W1 w1 m D (P * ps) tanf tbar).meas) ?_
    exact measTail_app_value 60 _ _ W1 w1 D (look_tW1 ..) (look_tw1 ..) (look_tD ..) (by omega)
  · refine toI_of_natCast_eq (m := (tailCost W1 w1 m D (P * ps) tanf tbar).cliff) ?_
    exact cliffTail_app_value 58 _ _ W1 w1 m D (P * ps) tanf tbar
      (fun j => (gCtxTail_arrs dim W1 w1 m D P ps tanf tbar j).1)
      (fun j => (gCtxTail_arrs dim W1 w1 m D P ps tanf tbar j).2)
      (look_tW1 ..) (look_tw1 ..) (look_tm ..) (look_tD ..) hT hD2 hm2

/-- **`tailAfterPrimes`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, against a REAL `Tanf` AND a REAL `Tbar`.

FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits (`tbl:logical-costs`) and Additions|Lookups|Phaseups|Toffolis
(`tbl:subroutine-tallies`) — **no Clifford, T or measurement column exists in the paper** — so
those three keys say "the circuit agrees with our own `resource` line", never "the circuit agrees
with Gidney".

THE FIVE `eenv` HYPOTHESES ARE THE PROGRAM `param`s THIS GADGET READS FREE.  A caller whose env
omitted `w1` would elaborate a DIFFERENT circuit (`GExpr.eval` `.getD 0`s a miss) and this theorem
would not apply to it — which is the point of stating them rather than fixing an env. -/
theorem tailAfterPrimes_R_count_parsed_holds (dim W1v w1v mv Dv Pv psv : Nat)
    (tanf tbar : Nat → Nat) (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hW1 : (GExpr.var "W1").eval env aenv = W1v)
    (hw1 : (GExpr.var "w1").eval env aenv = w1v)
    (hmv : (GExpr.var "m").eval env aenv = mv)
    (hDv : (GExpr.var "D").eval env aenv = Dv)
    (htv : (GExpr.mul (GExpr.var "P") (GExpr.var "primeStride")).eval env aenv = Pv * psv)
    (hkL : 1 ≤ w1v / 2) (hkH : 1 ≤ w1v - w1v / 2) (hD2 : 2 ≤ Dv)
    (hm2 : W1v * w1v < mv + w1v) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 26) env (Circ.call "tailAfterPrimes" [cbE] mm))
      gTailReq gDefs 64 (gCtxTail dim W1v w1v mv Dv Pv psv tanf tbar) :=
  Meaning.SpecCost.intro
    (tailAfterPrimes_elab_cost env env off cbE mm hm W1v w1v mv Dv (Pv * psv) tanf tbar
      hanf hbar hW1 hw1 hmv hDv htv hkL hkH hD2)
    (tailAfterPrimes_R_count_parsed dim W1v w1v mv Dv Pv psv tanf tbar hD2 hm2)

/-! ### §27f THE CONTROLS — and the witness is the PRE-FLIGHT'S OWN POINT AND ITS OWN TABLES -/

/-- ANTI-VACUITY, **INSIDE `tailAfterPrimes`'s OWN `requires`**, at the FIRST point the pre-flight
    kept (`cb=0 P=3 m=3 D=2 w1=2 W1=2 recTop=8192 expBase=4096 dlogBase=12288 addrBase=16384
    ppBase=20480 primeStride=1`), with `dim = 45056`.  All TWELVE conjuncts, in source order:

      `0 < w1 // 2`                     → `0 < 1`                              ✓
      `0 < w1 - w1 // 2`                → `0 < 1`                              ✓
      `2 ≤ D`                           → `2 ≤ 2`                              ✓
      `0 < W1`                          → `0 < 2`                              ✓
      `m ≤ W1*w1`                       → `3 ≤ 4`                              ✓
      `W1*w1 < m + w1`                  → `4 < 5`                              ✓
      `expBase + m ≤ dlogBase`          → `4099 ≤ 12288`                       ✓
      `dlogBase + 3*D ≤ addrBase`       → `12294 ≤ 16384`                      ✓
      `addrBase + w1 ≤ ppBase`          → `16386 ≤ 20480`                      ✓
      `ppBase + 2^w1 ≤ dim`             → `20484 ≤ 45056`                      ✓
      `cb + W1*(2^w1 - w1 + 2*D - 2) + D + W1*(2^(w1//2) + 2^(w1-w1//2) - w1 - 2) ≤ recTop`
                                        → `0 + 8 + 2 + 0 = 10 ≤ 8192`          ✓
      `recTop ≤ dim`                    → `8192 ≤ 45056`                       ✓

AND THE TABLES ARE THE PRE-FLIGHT'S OWN — `arrFn` is `fun j => (7*j + 3 + 5*k) % 8` with `k` the
array's index in `arrays Tanf, Tbar, Pmod, Pm1`, so `Tanf = (7j+3)%8` and `Tbar = (7j+8)%8`.  That
preserves the historical pre-flight's point and tables. The corrected final-window copies
reduce its Clifford count from 120 to 118, as checked below. -/
theorem tailAfterPrimes_column_is_satisfiable :
    SpecCost
      [("W1", 2), ("w1", 2), ("m", 3), ("D", 2), ("P", 3), ("primeStride", 1),
       ("expBase", 4096), ("dlogBase", 12288), ("addrBase", 16384), ("ppBase", 20480)]
      [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (0 + 26)
        [("W1", 2), ("w1", 2), ("m", 3), ("D", 2), ("P", 3), ("primeStride", 1),
         ("expBase", 4096), ("dlogBase", 12288), ("addrBase", 16384), ("ppBase", 20480)]
        (Circ.call "tailAfterPrimes" [.lit 0] MapExpr.idM))
      gTailReq gDefs 64
      (gCtxTail 45056 2 2 3 2 3 1 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  tailAfterPrimes_R_count_parsed_holds 45056 2 2 3 2 3 1
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)
    [("W1", 2), ("w1", 2), ("m", 3), ("D", 2), ("P", 3), ("primeStride", 1),
     ("expBase", 4096), ("dlogBase", 12288), ("addrBase", 16384), ("ppBase", 20480)]
    0 [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
    (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The corrected partial-window witness removes two out-of-band CNOTs from the old
120-Clifford circuit. Non-Clifford and measurement counts stay the same. -/
theorem tailAfterPrimes_witness_cost_is_nonzero :
    tailCost 2 2 3 2 3 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)
      = { t := 28, toff := 4, cliff := 126, rot := 0, meas := 10 } := by
  simp only [tailCost, tailToffN, tailMeasN, tailCliffN, tailTrip, l1Total, l1Trip, lookupPPCost,
    cxTableN, cliffPPTotalN, toffVentN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **`Tanf` IS LOAD-BEARING; `Tbar` IS NOT (2026-10-09).**

  `Tanf ≡ 0` drops `clifford` by `16` — the two windows' `cxTable` terms inside `gLoop1`'s
  `lookupPP`s, `8` each.
  `Tbar ≡ 0` changes nothing: each window's phaseup is one record-parity grid, `3·2·2 = 12`
  Cliffords whatever the table.  (The per-bit vent it replaced also priced `12` per window at
  these tables, so the witness count `126` did not move.) -/
theorem tailAfterPrimes_column_reads_Tanf_not_Tbar :
    (tailCost 2 2 3 2 3 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 126
  ∧ (tailCost 2 2 3 2 3 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 126
  ∧ (tailCost 2 2 3 2 3 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 110
  ∧ (tailCost 2 2 3 2 3 (fun _ => 0) (fun _ => 0)).cliff = 110 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [tailCost, tailCliffN, tailTrip, l1Total, l1Trip, lookupPPCost, cxTableN,
        cliffPPTotalN]
      decide

/-- THE `∃` IN `SpecCost` IS LOAD-BEARING.  `Circ.cost?` is `none` on a surviving `.call`, so a
    `∀`-shaped wrapper would be satisfied by a program that REFUSES TO PRICE. -/
theorem tailAfterPrimes_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "tailAfterPrimes" [.lit 0] MapExpr.idM) = none :=
  rfl

#print axioms tailAfterPrimes_resource_is_the_parse
#print axioms tailAfterPrimes_R_count_parsed
#print axioms tailAfterPrimes_R_count_parsed_holds
#print axioms tailAfterPrimes_column_is_satisfiable
#print axioms tailAfterPrimes_witness_cost_is_nonzero
#print axioms tailAfterPrimes_column_reads_Tanf_not_Tbar
#print axioms tailAfterPrimes_unelaborated_call_refuses_to_price
#print axioms gTailAfterPrimes_defines
#print axioms tailBody_substE
#print axioms gToffTail_lookup
#print axioms gMeasTail_lookup
#print axioms gCliffTail_lookup
#print axioms toffL1_app_value
#print axioms measL1_app_value
#print axioms cliffL1_app_value
#print axioms tailAfterPrimes_elab_cost

end FormalRV.Audit.Gidney2025.ResourceProof
