/-
  FormalRV.Audit.Gidney2025.Resource.Tail — §27-§30.

  * §27 `tailAfterPrimes` — the nineteenth column, and the first gadget whose free names are not
        all parameters.
  * §28 `gLoop4` — the twentieth column, `gLoop4Step` summed.
  * §29 `gUnloop3Step` — the vent ledger's third and last call site.
  * §30 `gUnloop3` — the twenty-second column, and the first with a REFLECTED sum.  §30c states
        the double reflection ONCE, at `g : Nat → Nat`; §30d records A FUEL FLOOR COMPUTED AT
        EACH of four loop levels rather than one guessed for all of them.

  Split out of `Gidney2025/ResourceProof.lean` on 2026-08-26; content byte-identical.

  ⚠ THE `private` KEYWORD WAS DROPPED FROM 36 HELPER LEMMAS ACROSS THE LANE, AND FROM NOTHING
  ELSE.  Seventeen of them are spent across what are now module boundaries (`qft_*` by §33,
  `l2_*`/`u2_*`/`l3Total_*` by §31, `evalF_sum_fin` by §30/§31/§32/§33), and a `private` cannot
  cross one.  THE SPLIT IS WHAT MADE THOSE CROSSINGS VISIBLE — inside one 17,101-line file they
  were invisible.  Every statement and every proof is unchanged.
-/
import FormalRV.Audit.Gidney2025.Resource.Loop3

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

/-! ## §27 ★★★★★★ `tailAfterPrimes` — THE NINETEENTH COLUMN, AND THE FIRST GADGET WHOSE FREE
NAMES ARE PROGRAM `param`s

★ **THE PRE-FLIGHT WAS RUN FIRST** (2026-08-25, owner's standing instruction):

  `--only tailAfterPrimes`                → **AGREES**, 813 tried / 810 discarded / **0 undecidable**
                                             / 3 kept, all five keys, every point GROUND and
                                             fuel-stable
  `--only tailAfterPrimes --zerotables`   → **AGREES**, same three points

and the two runs DISAGREE with each other on `clifford` — `120`/`122`/`388` against `88`/`90`/`279`
— which is the machine-checked form of "this column reads the tables".  A column whose two rails
printed the same number would be table-blind before a line of Lean was written.

⚠⚠ **THIS GADGET TAKES ONE PARAMETER AND MENTIONS TEN FREE NAMES.**  `tailAfterPrimes(cb)` is the
only column so far whose body reads `W1`, `w1`, `m`, `D`, `expBase`, `dlogBase`, `addrBase`,
`ppBase`, `P`, `primeStride` as PROGRAM `param`s rather than as gadget arguments.  `substE` touches
`cb` and nothing else, and `elab_call_idM` continues in the CALLER's `env` — so those ten resolve
against `eenv`, and the circuit half below takes their values as hypotheses on `eenv` instead of on
an argument list.  ★ That is not a weakening: `GExpr.eval` reads `.var` by NAME, so an `eenv`
missing one of them reads `0` (`GateLang.lean:79`, `.getD 0`) and the column would be quietly about
a different circuit.  Each of the five that MOVE a key is pinned by its own hypothesis.

★ THE LEDGER IS `gLoop1` + AN INLINED `mzDescending` + A VENT BAND, and every one of those three
already exists: §21 (`l1Total`), §6b (`mzDescCost`, reproved here as a leaf because the artifact
INLINES it), §25a (`gVent_band_cost`). -/

/-! ### §27a THE PARSE — the body, off the dump, with its ONE parameter abstracted

⚠ **NOT HAND-TRANSCRIBED.**  `scripts/ProbeG25TailBody.lean` (committed) `repr`-dumps the parsed
`GadgetDef`; this term is that dump with `GExpr.var "cb"` abstracted to the binder and
`MapExpr.gen (GExpr.var "#i")` written as its own name `MapExpr.idM`.  `gTailAfterPrimes_defines`
is the `rfl` that checks it against the parse, so a transcription slip is a BUILD FAILURE. -/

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
            [GExpr.var "w1",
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
                (Circ.forRange
                  "b"
                  (GExpr.lit 0)
                  (GExpr.var "D")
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
                    (Circ.call
                      "maskedPhaseFlips"
                      [GExpr.div
                         (GExpr.var "w1")
                         (GExpr.lit 2),
                       GExpr.sub
                         (GExpr.var "w1")
                         (GExpr.div
                           (GExpr.var "w1")
                           (GExpr.lit 2)),
                       GExpr.var "ppBase",
                       GExpr.add
                         (GExpr.var "ppBase")
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.div
                             (GExpr.var "w1")
                             (GExpr.lit 2))),
                       GExpr.add
                         (GExpr.mul
                           (GExpr.mul
                             (GExpr.var "j")
                             (GExpr.pow
                               (GExpr.lit 2)
                               (GExpr.var "w1")))
                           (GExpr.lit 4096))
                         (GExpr.mul
                           (GExpr.var "b")
                           (GExpr.pow
                             (GExpr.lit 2)
                             (GExpr.div
                               (GExpr.var "w1")
                               (GExpr.lit 2))))]
                      (MapExpr.idM))))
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
                      [GExpr.var "w1",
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

/-- ★ the ONE substitution this gadget admits.  ⚠ `rfl` — and that is the point: `substE` reaches
    every `cb` occurrence (six of them: the `gLoop1` argument, the inlined `measure` slot, the two
    `when` guards, and the two `powerProductRelease` record bases) and leaves the other ten names
    alone. -/
theorem tailBody_substE (x : GExpr) :
    (tailBody (.var "cb")).substE [("cb", x)] = tailBody x := rfl


/-! ### §27b THE LEDGER, AND THE CIRCUIT HALF

★ THREE STATEMENTS, and the artifact's own three `define`s line up with them one for one:
`toffL1`/`measL1`/`cliffL1` is the `gLoop1` call, the bare `+ D` is the INLINED `mzDescending` of
the dlog register, and `W1*toffVent(w1)` / the `Σ j < W1` is the vent loop. -/

/-- ★ one trip `j` of the vent loop: two `cxCascade(w1)`, the two half-brackets OPENED, the band of
    `D` cubes at stride `2^(w1//2)`, and the two half-brackets RELEASED.  ⚠ THE ONLY `j`-DEPENDENCE
    IS THE `Tbar` CUBE OFFSET `j·2^w1·4096` — every other summand is constant in `j`, which is why
    `t`, `toff` and `meas` collapse to a product and `cliff` does not. -/
def tailTrip (w1 D : Nat) (tb : Nat → Nat) (j : Nat) : Cost :=
  { t     := 7 * toffVentN w1
  , toff  := toffVentN w1
  , cliff := 2 * w1 + (cliffPPTotalN (w1 / 2) + cliffPPTotalN (w1 - w1 / 2)
               + 3 * czVentN (w1 / 2) (w1 - w1 / 2) D (j * 2 ^ w1 * 4096) tb)
  , rot   := 0
  , meas  := toffVentN w1 }

def tailToffN (W1 w1 D : Nat) : Nat := W1 * (2 ^ w1 - w1 - 1 + D - 1) + W1 * toffVentN w1

def tailMeasN (W1 w1 D : Nat) : Nat :=
  W1 * (2 ^ w1 - w1 - 1 + 2 * D - 1) + D + W1 * toffVentN w1

def tailCliffN (W1 w1 m D tv : Nat) (tanf tbar : Nat → Nat) : Nat :=
  (l1Total W1 w1 m D tv tanf).cliff + D + ∑ j ∈ Finset.range W1, (tailTrip w1 D tbar j).cliff

def tailCost (W1 w1 m D tv : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := 7 * tailToffN W1 w1 D
  , toff  := tailToffN W1 w1 D
  , cliff := tailCliffN W1 w1 m D tv tanf tbar
  , rot   := 0
  , meas  := tailMeasN W1 w1 D }

/-! ★ `l1Total`'s four collapsing fields.  `gLoop1`'s trip is constant in `j` on every key but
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

/-- ⚠ `omega` DOES NOT PROVE THIS — `W1 * (7 * X)` and `7 * (W1 * X)` are two different ATOMS to
    it, and it reports the failure as an arithmetic counterexample rather than as a normalisation
    gap.  `ring` is the right tactic; measured, not guessed. -/
theorem l1Total_t_eq (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    (l1Total W1 w1 m D tv tb).t = 7 * (l1Total W1 w1 m D tv tb).toff := by
  simp only [l1Total, l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem l1Total_rot_eq (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    (l1Total W1 w1 m D tv tb).rot = 0 := by
  simp [l1Total, l1Trip]

/-- ★ a `.var` READ IS BLIND TO A BINDER OF ANOTHER NAME.  Three of this column's five value
    hypotheses are stated on `eenv` and spent two binders deep (`j`, then `b`); this is the one
    step that carries them there, and it is why `2 ≤ w4`-style width facts never had to be
    restated per trip. -/
theorem eval_var_cons (v w : String) (h : (w == v) = false) (x : Nat) (env : VarEnv)
    (aenv : ArrEnv) :
    (GExpr.var v).eval ((w, x) :: env) aenv = (GExpr.var v).eval env aenv := by
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, h]

/-- ★ the INLINED `mzDescending` cell — `measure ⨾ when c[…]: X`.  ⚠ This is `mzDescCost`'s per-trip
    vector reproved as a LEAF: the artifact inlines the callee (for the `firstUnwrittenRead` reason
    its own comment gives), so §6b's `mzDescending_elab_cost` — which is about a `.call` — cannot be
    spent here.  Same numbers, different subject. -/
theorem cost_elab_mz_cell {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (e1 e2 e3 e4 : GExpr) :
    (elabAt gGadgets aenv (f + 3) env
        (Circ.seq (Circ.measure e1 e2) (Circ.cif e3 (Circ.X e4)))).costN? 0 lenv aenv
      = some { cliff := 1, meas := 1 } := rfl

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`tailAfterPrimes`'s CIRCUIT HALF, AT ABSTRACT WIDTHS AND TWO REAL TABLES.**

⚠ THE FUEL FLOOR IS COMPUTED FROM THE PARSE, not raised until it stopped moving.  Writing `F₀` for
the fuel at the call: the call peel puts the body at `F₀−1`; the body is a two-deep `⨾` spine, so
`gLoop1` sits at `F₀−2` and the two loops at `F₀−3`.  `gLoop1` demands `+23` ⇒ `F₀ ≥ 25`.  The `j`
loop's cell sits at `F₀−4` and is a SEVEN-statement spine, so its last two statements sit at
`F₀−10`; `powerProductRelease` demands `+13` ⇒ `F₀ ≥ 23`.  The vent band at `F₀−8` demands `+8` ⇒
`F₀ ≥ 16`.  **The deepest demand is `gLoop1`'s, not the loop's**, and `F₀ = 25` is that maximum.

⚠⚠ EVERY ARGUMENT EXPRESSION THAT CARRIES A VALUE HYPOTHESIS IS WRITTEN OUT, not left as `_`.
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
    (elabAt gGadgets aenv (f + 25) eenv
        (Circ.call "tailAfterPrimes" [cbE] mm)).costN? 0 lenv aenv
      = some (tailCost W1v w1v mv Dv tvv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gTailAfterPrimes_defines
  have hw1pos : 1 ≤ w1v := by omega
  have hsub : d.body.substE
      (d.params.zip ([cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = tailBody (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact tailBody_substE _
  rw [show f + 25 = (f + 24) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 24) eenv hfind [cbE] hm, hsub]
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
      (cost_forRange_body_sum lenv (f + 21) eenv "b" (.lit 0) (GExpr.var "D") _
        (fun _ => ({ cliff := 1, meas := 1 } : Cost)) Dv (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hDv)
        (fun k _ => cost_elab_mz_cell lenv _ (f + 18) _ _ _ _))
      (cost_forRange_body_sum lenv (f + 21) eenv "j" (.lit 0) (GExpr.var "W1") _
        (fun j => tailTrip w1v Dv tbar j) W1v (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hW1) ?cell))) ?fin
  case cell =>
    intro k _
    -- `w1` and `D` read through the `j` binder, and through the `j`-then-`b` pair
    have hw1j : (GExpr.var "w1").eval
        (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = w1v := by
      rw [eval_var_cons _ _ (by decide)]; exact hw1
    have hDvj : (GExpr.var "D").eval
        (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = Dv := by
      rw [eval_var_cons _ _ (by decide)]; exact hDv
    have hw1b : ∀ b : Nat, (GExpr.var "w1").eval
        (("b", (0 : Nat) + b) :: ("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = w1v := by
      intro b; rw [eval_var_cons _ _ (by decide)]; exact hw1j
    have hjb : ∀ b : Nat, (GExpr.var "j").eval
        (("b", (0 : Nat) + b) :: ("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = k := by
      intro b; rw [eval_var_cons _ _ (by decide)]; simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
    have hbb : ∀ b : Nat, (GExpr.var "b").eval
        (("b", (0 : Nat) + b) :: ("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = b := by
      intro b; simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cxCascade_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 17)
        (GExpr.var "w1") _ _ _ _ MapExpr.idM rfl w1v hw1j)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (gPowerProduct_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 12)
          (GExpr.div (GExpr.var "w1") (GExpr.lit 2)) _ _ MapExpr.idM rfl (w1v / 2)
          (by show (GExpr.var "w1").eval _ aenv / 2 = w1v / 2; rw [hw1j]) hkL)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (gPowerProduct_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 11)
            (GExpr.sub (GExpr.var "w1") (GExpr.div (GExpr.var "w1") (GExpr.lit 2))) _ _
            MapExpr.idM rfl (w1v - w1v / 2)
            (by show (GExpr.var "w1").eval _ aenv - (GExpr.var "w1").eval _ aenv / 2 = _;
                rw [hw1j]) hkH)
          (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
            (gVent_band_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 9)
              (GExpr.var "D") _
              (GExpr.div (GExpr.var "w1") (GExpr.lit 2))
              (GExpr.sub (GExpr.var "w1") (GExpr.div (GExpr.var "w1") (GExpr.lit 2))) _ _
              (GExpr.add
                (GExpr.mul (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.var "w1")))
                  (GExpr.lit 4096))
                (GExpr.mul (GExpr.var "b")
                  (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w1") (GExpr.lit 2)))))
              MapExpr.idM rfl
              Dv (w1v / 2) (w1v - w1v / 2) (k * 2 ^ w1v * 4096) tbar hbar hDvj
              (fun b => by
                show (GExpr.var "w1").eval _ aenv / 2 = w1v / 2
                rw [hw1b b])
              (fun b => by
                show (GExpr.var "w1").eval _ aenv - (GExpr.var "w1").eval _ aenv / 2 = _
                rw [hw1b b])
              (fun b => by
                show (GExpr.var "j").eval _ aenv * 2 ^ ((GExpr.var "w1").eval _ aenv) * 4096
                    + (GExpr.var "b").eval _ aenv
                        * 2 ^ ((GExpr.var "w1").eval _ aenv / 2) = _
                rw [hw1b b, hjb b, hbb b]))
            (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
              (gPowerProductRelease_elab_cost
                (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 3)
                (GExpr.div (GExpr.var "w1") (GExpr.lit 2)) _ _ _ MapExpr.idM rfl (w1v / 2)
                (by show (GExpr.var "w1").eval _ aenv / 2 = w1v / 2; rw [hw1j]))
              (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
                (gPowerProductRelease_elab_cost
                  (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 2)
                  (GExpr.sub (GExpr.var "w1") (GExpr.div (GExpr.var "w1") (GExpr.lit 2))) _ _ _
                  MapExpr.idM rfl (w1v - w1v / 2)
                  (by show (GExpr.var "w1").eval _ aenv - (GExpr.var "w1").eval _ aenv / 2 = _;
                      rw [hw1j]))
                (cxCascade_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv
                  (f + 12) (GExpr.var "w1") _ _ _ _ MapExpr.idM rfl w1v hw1j))))))) ?_
    simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, cxCascadeCost, ppCost,
      ppRelCost, tailTrip, cliffPPTotalN, toffVentN, Cost.mk.injEq]
    and_intros <;> first | omega | ring | trivial
  case fin =>
    simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq,
      tailCost, tailToffN, tailMeasN, tailCliffN, tailTrip, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ht1, ht2, ht3, ht4]
    and_intros <;> first | omega | ring | trivial


/-! ### §27c THE SPEC HALF — AND §21's THREE `L1` LEMMAS, RE-STATED AT AN ARBITRARY `Ctx`

⚠⚠ **§21c's `toffL1_evalF` / `measL1_evalF` / `cliffL1_evalF` CANNOT BE SPENT HERE, AND THAT IS A
REAL GAP AND NOT A COPY JOB.**  All three are stated at `gCtxL1 dim W1 w1 m D tOff tb` — a context
PINNED to `gLoop1`'s own block, carrying ONE array channel and the variable `tOff`.
`tailAfterPrimes` reaches them from INSIDE `cliffTail`'s callee context, which carries `Tbar` as
well and binds `tOff` to `P·primeStride`; a `gCtxL1`-shaped lemma does not typecheck there.  The
three below are the same arithmetic at an arbitrary `c` and arbitrary argument `SExpr`s, and
nothing is lost: §21's own weld could equally have used them.

★ THEY ALSO ANSWER IN CLOSED FORM WHERE §21's ANSWER IN A `Σ`.  `gLoop1`'s trip is constant in `j`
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
/-- ★★★★ `cliffL1` at an arbitrary `Ctx`.  ⚠ `hm2` — `W1·w1 < m + w1`, the block's own `requires`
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
          (by rw [evalF_var_any, hD2']))]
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
            (SExpr.add (SExpr.mul (.lit 2) (.var "w1"))
              (SExpr.app "cliffVent"
                [.var "w1", .var "D",
                 SExpr.mul (SExpr.mul (.var "j") (SExpr.pow (.lit 2) (.var "w1")))
                   (.lit 4096)]))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ `toffTail`'s ARGUMENT IS DEAD AND ITS FREE NAMES ARE NOT.  `toffTail(tOff)` never mentions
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
/-- ★★★★★★ **`cliffTail(tOff)` — THE ONLY LINE OF THIS COLUMN THAT READS EITHER TABLE, AND IT
    READS BOTH.**  `cliffL1 → cliffLk → cxTable → Tanf[·]`; the `Σ j < W1` → `cliffVent → czVent →
    Tbar[·]`.  ⚠ THE `Σ`'s CELL IS NOT CONSTANT IN `j` — the cube offset is `j·2^w1·4096` — so this
    is the one key that cannot collapse to a product, on either side.

⚠ `tOff` IS LIVE HERE, unlike in `toffTail`/`measTail`: `cliffL1`'s fifth argument IS `tOff`, so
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
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  -- the `Σ j < W1` half
  have hsum : SExpr.evalF gDefs (F + 5) c1
      (SExpr.sum "j" (.var "W1")
        (SExpr.add (SExpr.mul (.lit 2) (.var "w1"))
          (SExpr.app "cliffVent"
            [.var "w1", .var "D",
             SExpr.mul (SExpr.mul (.var "j") (SExpr.pow (.lit 2) (.var "w1"))) (.lit 4096)])))
      = ((∑ j ∈ Finset.range W1v, (tailTrip w1v Dv tbar j).cliff : ℕ) : ℂ) := by
    rw [evalF_sum_nat gDefs (F + 5) c1 "j" _ _ W1v
        (fun j => (tailTrip w1v Dv tbar j).cliff) ?hbd ?hbo, sum_map_range_eq_finset_sum]
    case hbd => rw [evalF_var_any, hW1]; exact toN_of_natCast _
    case hbo =>
      intro i _
      have hw2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
        rw [Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
      have hD2' : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "D" = ((Dv : ℕ) : ℂ) := by
        rw [Ctx.withVar]; rw [← hDD]; simp [Ctx.lookupVar]
      have hj2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "j" = ((i : ℕ) : ℂ) := by
        simp [Ctx.withVar, Ctx.lookupVar]
      have hbar2 : ∀ j, (c1.withVar "j" ((i : ℕ) : ℂ)).lookupArr "Tbar" j
          = ((tbar j : ℕ) : ℂ) := fun j => hbar1 j
      exact evalF_add_nat gDefs (F + 5) _ _ _ (2 * w1v)
        (cliffPPTotalN (w1v / 2) + cliffPPTotalN (w1v - w1v / 2)
          + 3 * czVentN (w1v / 2) (w1v - w1v / 2) Dv (i * 2 ^ w1v * 4096) tbar)
        (evalF_mul_nat gDefs (F + 5) _ _ _ 2 w1v (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw2]))
        (cliffVent_app_value (F + 1) _ _ _ _ w1v Dv (i * 2 ^ w1v * 4096) tbar hbar2
          (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hD2'])
          (evalF_mul_nat gDefs (F + 4) _ _ _ (i * 2 ^ w1v) 4096
            (evalF_mul_nat gDefs (F + 4) _ _ _ i (2 ^ w1v) (by rw [evalF_var_any, hj2])
              (evalF_pow_nat gDefs (F + 4) _ _ _ 2 w1v (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw2])))
            (evalF_lit_any _ _ _ _)))
  exact evalF_add_nat gDefs (F + 5) c1 _ _
    ((∑ j ∈ Finset.range W1v, (l1Trip w1v mv Dv tv tanf j).cliff) + Dv)
    (∑ j ∈ Finset.range W1v, (tailTrip w1v Dv tbar j).cliff)
    (evalF_add_nat gDefs (F + 5) c1 _ _
      (∑ j ∈ Finset.range W1v, (l1Trip w1v mv Dv tv tanf j).cliff) Dv
      (cliffL1_app_value F c1 _ _ _ _ _ W1v w1v mv Dv tv tanf hanf1
        (by rw [evalF_var_any, hW1]) (by rw [evalF_var_any, hw1]) (by rw [evalF_var_any, hmm])
        (by rw [evalF_var_any, hDD]) (by rw [evalF_var_any, hTT]) hD2 hm2)
      (by rw [evalF_var_any, hDD]))
    hsum


/-! ### §27e ★★★★★★ **`tailAfterPrimes` — THE NINETEENTH COLUMN, WELDED**

⚠ **THE CONTEXT CARRIES SIX VARIABLES AND TWO ARRAY CHANNELS.**  The six are the ones the three
`Tail` lines actually name — `W1`, `w1`, `m`, `D`, `P`, `primeStride` — read off
`70_Gidney2025.prog:177-179` and `:1716-1737`, not guessed.  Both tables are needed for the reason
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

/-- ★★ BOTH CHANNELS REACHABLE, AS A CONJUNCTION.  The second conjunct is the one that would be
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

qparmspec_def gTailReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "tailAfterPrimes"

theorem tailAfterPrimes_resource_is_the_parse :
    gTailReq.resource =
      [ (ResKey.toffoli, .app "toffTail" [.mul (.var "P") (.var "primeStride")])
      , (ResKey.t, .mul (.lit 7) (.app "toffTail" [.mul (.var "P") (.var "primeStride")]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measTail" [.mul (.var "P") (.var "primeStride")])
      , (ResKey.clifford, .app "cliffTail" [.mul (.var "P") (.var "primeStride")]) ] := rfl

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.

⚠ UNLIKE §26g, THE SPEC SIDE HERE CARRIES TWO HYPOTHESES, and both are conjuncts of the block's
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

/-- ★★★★★★ **`tailAfterPrimes`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, against a REAL `Tanf` AND a REAL `Tbar`.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits (`tbl:logical-costs`) and Additions|Lookups|Phaseups|Toffolis
(`tbl:subroutine-tallies`) — **no Clifford, T or measurement column exists in the paper** — so
those three keys say "the circuit agrees with our own `resource` line", never "the circuit agrees
with Gidney".

⚠ THE FIVE `eenv` HYPOTHESES ARE THE PROGRAM `param`s THIS GADGET READS FREE.  A caller whose env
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
      (elabAt gGadgets aenv (off + 25) env (Circ.call "tailAfterPrimes" [cbE] mm))
      gTailReq gDefs 64 (gCtxTail dim W1v w1v mv Dv Pv psv tanf tbar) :=
  Meaning.SpecCost.intro
    (tailAfterPrimes_elab_cost env env off cbE mm hm W1v w1v mv Dv (Pv * psv) tanf tbar
      hanf hbar hW1 hw1 hmv hDv htv hkL hkH hD2)
    (tailAfterPrimes_R_count_parsed dim W1v w1v mv Dv Pv psv tanf tbar hD2 hm2)

/-! ### §27f ⚠⚠ THE CONTROLS — and the witness is the PRE-FLIGHT'S OWN POINT AND ITS OWN TABLES -/

/-- ⚠ ANTI-VACUITY, **INSIDE `tailAfterPrimes`'s OWN `requires`**, at the FIRST point the pre-flight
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

★★ AND THE TABLES ARE THE PRE-FLIGHT'S OWN — `arrFn` is `fun j => (7*j + 3 + 5*k) % 8` with `k` the
array's index in `arrays Tanf, Tbar, Pmod, Pm1`, so `Tanf = (7j+3)%8` and `Tbar = (7j+8)%8`.  That
is what makes `tailAfterPrimes_witness_cost_is_nonzero` below reproduce the pre-flight's own
measured `clifford = 120`, and not merely some self-consistent number of ours. -/
theorem tailAfterPrimes_column_is_satisfiable :
    SpecCost
      [("W1", 2), ("w1", 2), ("m", 3), ("D", 2), ("P", 3), ("primeStride", 1),
       ("expBase", 4096), ("dlogBase", 12288), ("addrBase", 16384), ("ppBase", 20480)]
      [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (0 + 25)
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

/-- ★★★★ **THE WITNESS PRICES TO THE PRE-FLIGHT'S OWN VECTOR.**  `toffoli 4 · t 28 · clifford 120 ·
    meas 10` is exactly what `ProbeSpecPreflight` measured on the elaborated circuit at this point
    (2026-08-25) — an INDEPENDENT implementation of the walk, in ℚ, in a different file.  Two
    counters agreeing on a nonzero vector is the check; two agreeing on zero would not be.

⚠ RETRACTED: my first pass checked these numbers at `Tanf = Tbar = id` and got `120` and `122` on
the pre-flight's first two points — and `386` against its `388` on the third.  The two matches were
LUCK; the pre-flight's tables are `(7j+3+5k) % 8`, not `id`.  A two-point agreement is not evidence
of the right table. -/
theorem tailAfterPrimes_witness_cost_is_nonzero :
    tailCost 2 2 3 2 3 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)
      = { t := 28, toff := 4, cliff := 120, rot := 0, meas := 10 } := by
  simp only [tailCost, tailToffN, tailMeasN, tailCliffN, tailTrip, l1Total, l1Trip, lookupPPCost,
    cxTableN, cliffPPTotalN, toffVentN, czVentN, czTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **AND BOTH TABLES ARE LOAD-BEARING, SEPARATELY.**

  `Tbar ≡ 0` alone drops `clifford` by `24` — the two vent bands' `3·czVent` terms, `12` each.
  `Tanf ≡ 0` alone drops it by `8`  — the two `cxTable` terms inside `gLoop1`'s `lookupPP`.

★ THE TWO DEFICITS ARE DIFFERENT NUMBERS, so a column that read one table through the other's
  channel would not survive this check either.  ★★ AND THE ALL-ZERO CORNER IS `88`, which is what
  the pre-flight printed under `--zerotables` at this very point — so the CONTROL rail agrees too,
  not just the live one. -/
theorem tailAfterPrimes_column_is_not_table_blind :
    (tailCost 2 2 3 2 3 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 120
  ∧ (tailCost 2 2 3 2 3 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 96
  ∧ (tailCost 2 2 3 2 3 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 112
  ∧ (tailCost 2 2 3 2 3 (fun _ => 0) (fun _ => 0)).cliff = 88 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [tailCost, tailCliffN, tailTrip, l1Total, l1Trip, lookupPPCost, cxTableN,
        cliffPPTotalN, czVentN, czTableN]
      decide

/-- ⚠ THE `∃` IN `SpecCost` IS LOAD-BEARING.  `Circ.cost?` is `none` on a surviving `.call`, so a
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
#print axioms tailAfterPrimes_column_is_not_table_blind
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


/-! ## §28 ★★★★★★ `gLoop4` — THE TWENTIETH COLUMN, AND `gLoop4Step` SUMMED

★ **THE PRE-FLIGHT WAS RUN FIRST** (2026-08-25):
`--only gLoop4 --pin W4=2,ell=2,f=21,trunc=2000000,P=1` → **AGREES**, `3 tried / 0 DISCARDED /
0 undecidable / 3 kept` at `w4 = 2, 3, 4`, all five keys, every point GROUND and fuel-stable.

⚠ THE PIN IS NOT COSMETIC.  `gLoop4`'s `requires` carries `trunc ≤ 2^f` AND
`P·W4·(Mtrunc(765770679491,20) − 1) < trunc`.  With `Mtrunc − 1 = 730294` and `W4 = P = 1·2`, the
second forces `trunc > 1460588` and the first then forces `f ≥ 21` — which is why the anti-vacuity
point below is at `f = 21` and not at `gLoop4Step`'s `f = 2`.  `gLoop4Step` has no `trunc ≤ 2^f`
conjunct; its parent does.

★ ONE STATEMENT, and §25/§26 already price it.  This column is `cost_call_forRange_sum_bdd` over
`gLoop4Step` and NOTHING ELSE — no new rule, no new induction. -/

/-- the parsed cell of `gLoop4`, as a function of the nine argument expressions it mentions.
    ⚠ `W4` does NOT appear in the cell — it is the trip COUNT and nothing else, exactly as `W1` is
    absent from `l1Cell`. -/
def l4Cell (w4 fE tr rb ab ad pb tO cb : GExpr) : Circ :=
  Circ.call "gLoop4Step"
    [w4, fE, tr, rb, ab, ad, pb, .var "j",
     GExpr.add tO (GExpr.mul (GExpr.mul (.var "j") (.lit 2)) (GExpr.pow (.lit 2) w4)),
     GExpr.add cb (GExpr.mul (.var "j")
       (GExpr.sub
         (GExpr.add
           (GExpr.add
             (GExpr.add (GExpr.mul (.lit 2) (GExpr.sub (GExpr.pow (.lit 2) w4) w4))
               (GExpr.mul (.lit 5) fE))
             (GExpr.pow (.lit 2) (GExpr.div w4 (.lit 2))))
           (GExpr.pow (.lit 2) (GExpr.sub w4 (GExpr.div w4 (.lit 2)))))
         w4))]
    MapExpr.idM

theorem gLoop4_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop4" = some d
      ∧ d.params = ["w4", "W4", "f", "trunc", "resBase", "accBase", "addrBase", "ppBase",
                    "tOff", "cb"]
      ∧ d.body = Circ.forRange "j" (.lit 0) (.var "W4")
          (l4Cell (.var "w4") (.var "f") (.var "trunc") (.var "resBase") (.var "accBase")
            (.var "addrBase") (.var "ppBase") (.var "tOff") (.var "cb")) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ trip `j` is `gLoop4Step` at cube `tOff + j·2·2^w4`.  ⚠ `toff`, `t` and `meas` do NOT depend
    on the cube, so those three collapse to a product; `cliff` reads both tables THROUGH the cube
    and does not. -/
def l4Trip (w4 e trv tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) : Cost :=
  l4StepCost w4 e (tOff + j * 2 * 2 ^ w4) trv tanf tbar

def l4Total (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).t
  , toff  := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).toff
  , cliff := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).cliff
  , rot   := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).rot
  , meas  := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).meas }

theorem l4Total_toff_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).toff
      = W4 * (2 * (2 ^ w4 - w4 - 1) + 3 * (e + 1) + 1 + toffVentN w4) := by
  simp only [l4Total, l4Trip, l4StepCost, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem l4Total_meas_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).meas
      = W4 * (2 * (2 ^ w4 - w4 - 1) + 5 * (e + 1) + 4 + toffVentN w4) := by
  simp only [l4Total, l4Trip, l4StepCost, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem l4Total_t_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).t
      = 7 * (l4Total w4 W4 e trv tOff tanf tbar).toff := by
  simp only [l4Total, l4Trip, l4StepCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem l4Total_rot_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).rot = 0 := by
  simp [l4Total, l4Trip, l4StepCost]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gLoop4`'s CIRCUIT HALF.**  ⚠ FUEL FLOOR FROM THE PARSE:
`cost_call_forRange_sum_bdd` concludes at `F + 2` with the cell at `F`, and the cell is a single
`gLoop4Step` call demanding `+32` — so `F = f + 32` and the column sits at `f + 34`.  There is no
`⨾` spine here at all, which is why the floor is the cell's demand plus exactly the two peels
(the call and the `for`) and not more. -/
theorem gLoop4_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE W4E fE trE rbE abE adE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w4v W4v e trv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w4v) (hW4E : W4E.eval eenv aenv = W4v)
    (hfE : fE.eval eenv aenv = e + 1) (htrE : trE.eval eenv aenv = trv)
    (htE : tE.eval eenv aenv = tv) (hw : 2 ≤ w4v) :
    -- ⚠ f+34 -> f+38 (2026-09-01): its trip cell is `gLoop4Step_elab_cost`, whose fuel rose by four
    --   when the artifact flattened a `@ shift(accBase):` block into five spine links.
    (elabAt gGadgets aenv (f + 38) eenv
        (Circ.call "gLoop4" [wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE] mm)).costN?
          0 lenv aenv
      = some (l4Total w4v W4v e trv tv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop4_defines
  have hsub : d.body.substE (d.params.zip
      ([wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "j" (.lit 0) (.lit (W4E.eval eenv aenv))
          (l4Cell (.lit (wE.eval eenv aenv)) (.lit (fE.eval eenv aenv))
            (.lit (trE.eval eenv aenv)) (.lit (rbE.eval eenv aenv)) (.lit (abE.eval eenv aenv))
            (.lit (adE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (tE.eval eenv aenv))
            (.lit (cbE.eval eenv aenv))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 36) hfind
    [wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE] hm (by decide) hsub
    (l4Trip w4v e trv tv tanf tbar) W4v ?_ ?_) rfl
  · show W4E.eval eenv aenv - 0 = W4v
    rw [hW4E]; omega
  · intro k _
    have hcube : (GExpr.add (.lit (tE.eval eenv aenv))
          (GExpr.mul (GExpr.mul (.var "j") (.lit 2))
            (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv))))).eval
            (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = tv + k * 2 * 2 ^ w4v := by
      simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.getD_some, hwE, htE, Nat.zero_add]
    rw [l4Cell]
    exact gLoop4Step_elab_cost _ lenv f _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w4v e (tv + k * 2 * 2 ^ w4v) trv tanf tbar hanf hbar
      (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v; simpa using hwE)
      (by show (GExpr.lit (fE.eval eenv aenv)).eval _ aenv = e + 1; simpa using hfE)
      (by show (GExpr.lit (trE.eval eenv aenv)).eval _ aenv = trv; simpa using htrE)
      hcube hw

/-! ### §28a THE SPEC HALF — two products and one `Σ` -/

theorem gToffL4_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL4") = some ("toffL4", d)
      ∧ d.params = ["wW", "WF", "fW"]
      ∧ d.body = SExpr.mul (.var "WF") (SExpr.app "toffL4Step" [.var "wW", .var "fW"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL4_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL4") = some ("measL4", d)
      ∧ d.params = ["wW", "WF", "fW"]
      ∧ d.body = SExpr.mul (.var "WF") (SExpr.app "measL4Step" [.var "wW", .var "fW"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL4_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL4") = some ("cliffL4", d)
      ∧ d.params = ["wW", "WF", "fW", "tr", "tOff"]
      ∧ d.body = SExpr.sum "j" (.var "WF")
          (SExpr.app "cliffL4Step"
            [.var "wW", .var "fW", .var "tr",
             SExpr.add (.var "tOff")
               (SExpr.mul (SExpr.mul (.var "j") (.lit 2)) (SExpr.pow (.lit 2) (.var "wW")))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem toffL4_app_value (F : Nat) (c : Ctx) (wE WE fE : SExpr) (wv Wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((wv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 3) c WE = ((Wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 3) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "toffL4" [wE, WE, fE])
      = ((Wv * (2 * (2 ^ wv - wv - 1) + 3 * fv + 1 + toffVentN wv) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL4_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "toffL4" "toffL4" [wE, WE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WF", "fW"].zip ([wE, WE, fE].map
        (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hW1 : c1.lookupVar "WF" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_mul_nat gDefs (F + 3) c1 _ _ Wv _ (by rw [evalF_var_any, hW1])
    (toffL4Step_app_value F c1 _ _ wv fv (by rw [evalF_var_any, hw1])
      (by rw [evalF_var_any, hf1]))

theorem measL4_app_value (F : Nat) (c : Ctx) (wE WE fE : SExpr) (wv Wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((wv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 3) c WE = ((Wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 3) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "measL4" [wE, WE, fE])
      = ((Wv * (2 * (2 ^ wv - wv - 1) + 5 * fv + 4 + toffVentN wv) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL4_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "measL4" "measL4" [wE, WE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WF", "fW"].zip ([wE, WE, fE].map
        (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hW1 : c1.lookupVar "WF" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_mul_nat gDefs (F + 3) c1 _ _ Wv _ (by rw [evalF_var_any, hW1])
    (measL4Step_app_value F c1 _ _ wv fv (by rw [evalF_var_any, hw1])
      (by rw [evalF_var_any, hf1]))

set_option maxHeartbeats 1000000 in
/-- ★★★★ `cliffL4` — the `Σ` whose cell moves BOTH tables, through the cube `tOff + j·2·2^w4`.
    ⚠ Written at `fW = e + 1` for the reason §26d gives: it is the block's own `1 ≤ f`, and it is
    what makes `cliffL4Step`'s two ℕ subtractions honest. -/
theorem cliffL4_app_value (F : Nat) (c : Ctx) (wE WE fE trE tE : SExpr)
    (wv Wv e trv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 5) c wE = ((wv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 5) c WE = ((Wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 5) c fE = (((e + 1 : ℕ)) : ℂ))
    (htr : SExpr.evalF gDefs (F + 5) c trE = ((trv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 5) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 6) c (SExpr.app "cliffL4" [wE, WE, fE, trE, tE])
      = ((∑ j ∈ Finset.range Wv, (l4Trip wv e trv tv tanf tbar j).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL4_lookup
  set c1 : Ctx := calleeCtx gDefs (F + 5) c d [wE, WE, fE, trE, tE] with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hw]
  have hW1 : c1.lookupVar "WF" = ((Wv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hW]
  have hf1 : c1.lookupVar "fW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hf]
  have htr1 : c1.lookupVar "tr" = ((trv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, htr]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, ht]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  refine Eq.trans (evalF_app_sum_nat gDefs (F + 5) c "cliffL4" "cliffL4" _ d "j" _ _
    Wv (fun j => (l4Trip wv e trv tv tanf tbar j).cliff) hfind hbody ?_ ?_) rfl
  · rw [← hc1, evalF_var_any, hW1]
    exact toN_of_natCast _
  · intro i _
    have hc2eq : (calleeCtx gDefs (F + 5) c d [wE, WE, fE, trE, tE]).withVar "j" ((i : ℕ) : ℂ)
        = c1.withVar "j" ((i : ℕ) : ℂ) := by rw [hc1]
    rw [hc2eq]
    have hw2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "wW" = ((wv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hf2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "fW" = (((e + 1 : ℕ)) : ℂ) := by
      rw [Ctx.withVar]; rw [← hf1]; simp [Ctx.lookupVar]
    have htr2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "tr" = ((trv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← htr1]; simp [Ctx.lookupVar]
    have ht2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
    have hj2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "j" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hanf2 : ∀ j, (c1.withVar "j" ((i : ℕ) : ℂ)).lookupArr "Tanf" j
        = ((tanf j : ℕ) : ℂ) := fun j => hanf1 j
    have hbar2 : ∀ j, (c1.withVar "j" ((i : ℕ) : ℂ)).lookupArr "Tbar" j
        = ((tbar j : ℕ) : ℂ) := fun j => hbar1 j
    exact cliffL4Step_app_value F _ _ _ _ _ wv e trv (tv + i * 2 * 2 ^ wv) tanf tbar
      hanf2 hbar2 (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hf2])
      (by rw [evalF_var_any, htr2])
      (evalF_add_nat gDefs (F + 4) _ _ _ tv (i * 2 * 2 ^ wv) (by rw [evalF_var_any, ht2])
        (evalF_mul_nat gDefs (F + 4) _ _ _ (i * 2) (2 ^ wv)
          (evalF_mul_nat gDefs (F + 4) _ _ _ i 2 (by rw [evalF_var_any, hj2])
            (evalF_lit_any _ _ _ _))
          (evalF_pow_nat gDefs (F + 4) _ _ _ 2 wv (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hw2]))))

/-! ### §28b ★★★★★★ **THE TWENTIETH COLUMN, WELDED** -/

noncomputable def gCtxL4 (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w4", w4), ("W4", W4), ("f", f), ("trunc", trunc), ("tOff", tOff)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxL4_vars (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w4", ((w4 : ℕ) : ℂ)), ("W4", ((W4 : ℕ) : ℂ))
      , ("f", ((f : ℕ) : ℂ)), ("trunc", ((trunc : ℕ) : ℂ))
      , ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxL4_arrs (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxL4]

theorem look_L4w (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "w4" = ((w4 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4W (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "W4" = ((W4 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4f (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "f" = ((f : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4tr (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "trunc" = ((trunc : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4t (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

qparmspec_def gL4Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop4"

theorem gLoop4_resource_is_the_parse :
    gL4Req.resource =
      [ (ResKey.toffoli, .app "toffL4" [.var "w4", .var "W4", .var "f"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL4" [.var "w4", .var "W4", .var "f"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL4" [.var "w4", .var "W4", .var "f"])
      , (ResKey.clifford,
          .app "cliffL4" [.var "w4", .var "W4", .var "f", .var "trunc", .var "tOff"]) ] := rfl

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED, and — as in §26g — **no hypothesis at all on
    the SPEC side**.  Writing `f = e + 1` is what buys that. -/
theorem gLoop4_R_count_parsed (dim w4 W4 e trv tv : Nat) (tanf tbar : Nat → Nat) :
    specCostOK gL4Req gDefs 64 (gCtxL4 dim w4 W4 (e + 1) trv tv tanf tbar)
      (l4Total w4 W4 e trv tv tanf tbar) := by
  intro key val hmem
  rw [gLoop4_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF gDefs 64 (gCtxL4 dim w4 W4 (e + 1) trv tv tanf tbar)
      (.app "toffL4" [.var "w4", .var "W4", .var "f"])
      = (((l4Total w4 W4 e trv tv tanf tbar).toff : ℕ) : ℂ) := by
    rw [l4Total_toff_eq]
    exact toffL4_app_value 60 _ _ _ _ w4 W4 (e + 1)
      (by rw [evalF_var_any, look_L4w]) (by rw [evalF_var_any, look_L4W])
      (by rw [evalF_var_any, look_L4f])
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff, l4Total_t_eq]
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).rot) ?_
    rw [evalF_lit_any, l4Total_rot_eq]
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).meas) ?_
    rw [l4Total_meas_eq]
    exact measL4_app_value 60 _ _ _ _ w4 W4 (e + 1)
      (by rw [evalF_var_any, look_L4w]) (by rw [evalF_var_any, look_L4W])
      (by rw [evalF_var_any, look_L4f])
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).cliff) ?_
    exact cliffL4_app_value 58 _ _ _ _ _ _ w4 W4 e trv tv tanf tbar
      (fun j => (gCtxL4_arrs dim w4 W4 (e + 1) trv tv tanf tbar j).1)
      (fun j => (gCtxL4_arrs dim w4 W4 (e + 1) trv tv tanf tbar j).2)
      (by rw [evalF_var_any, look_L4w]) (by rw [evalF_var_any, look_L4W])
      (by rw [evalF_var_any, look_L4f]) (by rw [evalF_var_any, look_L4tr])
      (by rw [evalF_var_any, look_L4t])

/-- ★★★★★★ **`gLoop4`'s COLUMN HOLDS** — five keys, on the ELABORATED call, against a real `Tanf`
    AND a real `Tbar`.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only — Gidney 2025 publishes
no Clifford, T or measurement column. -/
theorem gLoop4_R_count_parsed_holds (dim w4v W4v e trv tv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (wE W4E fE trE rbE abE adE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval env aenv = w4v) (hW4E : W4E.eval env aenv = W4v)
    (hfE : fE.eval env aenv = e + 1) (htrE : trE.eval env aenv = trv)
    (htE : tE.eval env aenv = tv) (hw : 2 ≤ w4v) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 38) env
        (Circ.call "gLoop4" [wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE] mm))
      gL4Req gDefs 64 (gCtxL4 dim w4v W4v (e + 1) trv tv tanf tbar) :=
  Meaning.SpecCost.intro
    (gLoop4_elab_cost env env off wE W4E fE trE rbE abE adE pbE tE cbE mm hm
      w4v W4v e trv tv tanf tbar hanf hbar hwE hW4E hfE htrE htE hw)
    (gLoop4_R_count_parsed dim w4v W4v e trv tv tanf tbar)

/-! ### §28c ⚠⚠ THE CONTROLS -/

/-- ⚠ ANTI-VACUITY, **INSIDE `gLoop4`'s OWN `requires`**, at the pre-flight's own third kept point
    (`w4=4 W4=2 f=21 trunc=2000000 resBase=0 accBase=16384 addrBase=24576 ppBase=28672 tOff=12288
    cb=8192 P=1 ell=2 recTop=20480 primeStride=1 offL4=12288`, `i = 0`, `acc0 = 0`, `dim = 45056`).
    All TWELVE conjuncts, in source order:

      `2 ≤ w4`                                   → `2 ≤ 4`                          ✓
      `1 ≤ f`                                    → `1 ≤ 21`                         ✓
      `ell + 1 ≤ W4*w4`                          → `3 ≤ 8`                          ✓
      `trunc ≤ 2^f`                              → `2000000 ≤ 2097152`              ✓
      `P*W4*(Mtrunc(765770679491,20) − 1) < trunc`→ `1·2·730294 = 1460588 < 2000000` ✓
      `tOff = i*primeStride + offL4`              → `12288 = 0 + 12288`              ✓
      `acc0 + W4*(Mtrunc − 1) < trunc`            → `0 + 1460588 < 2000000`          ✓
      `resBase ≤ accBase`                         → `0 ≤ 16384`                     ✓
      `accBase + 3*(f+2) ≤ addrBase`              → `16384 + 69 = 16453 ≤ 24576`     ✓
      `addrBase + w4 ≤ ppBase`                    → `24580 ≤ 28672`                  ✓
      `ppBase + 2^w4 ≤ dim`                       → `28688 ≤ 45056`                  ✓
      `cb + W4*(2*(2^w4−w4) + 5f + 2^(w4//2) + 2^(w4−w4//2) − w4) ≤ recTop`
                                                  → `8192 + 2·133 = 8458 ≤ 20480`    ✓
      `recTop ≤ dim`                              → `20480 ≤ 45056`                  ✓

⚠ THE `f = 21` IS FORCED, not chosen for comfort: conjuncts 4 and 5 together give `2^f ≥ trunc >
1460588`.  `gLoop4Step`'s own witness sits at `f = 2` because IT has no `trunc ≤ 2^f` conjunct. -/
theorem gLoop4_column_is_satisfiable :
    SpecCost [] [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (0 + 34) []
        (Circ.call "gLoop4"
          [.lit 4, .lit 2, .lit 21, .lit 2000000, .lit 0, .lit 16384, .lit 24576, .lit 28672,
           .lit 12288, .lit 8192] MapExpr.idM))
      gL4Req gDefs 64
      (gCtxL4 45056 4 2 21 2000000 12288
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gLoop4_R_count_parsed_holds 45056 4 2 20 2000000 12288
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) [] 0
    [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
    (.lit 4) (.lit 2) (.lit 21) (.lit 2000000) (.lit 0) (.lit 16384) (.lit 24576) (.lit 28672)
    (.lit 12288) (.lit 8192) MapExpr.idM rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

/-- ★★★★ **THE WITNESS PRICES TO THE PRE-FLIGHT'S OWN VECTOR** — `toffoli 176 · t 1232 ·
    clifford 3948 · meas 266`, exactly what `ProbeSpecPreflight` measured on the elaborated circuit
    at this point (2026-08-25), by an independent walk in ℚ in another file. -/
theorem gLoop4_witness_cost_is_nonzero :
    l4Total 4 2 20 2000000 12288 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)
      = { t := 1232, toff := 176, cliff := 3948, rot := 0, meas := 266 } := by
  simp only [l4Total, l4Trip, l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN,
    czVentN, czTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **BOTH TABLES LOAD-BEARING, SEPARATELY.**  `Tbar ≡ 0` costs `1584`, `Tanf ≡ 0` costs `96`.
    TWO DIFFERENT DEFICITS, so a column reading one table through the other's channel fails here. -/
theorem gLoop4_column_is_not_table_blind :
    (l4Total 4 2 20 2000000 12288 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff
      = 3948
  ∧ (l4Total 4 2 20 2000000 12288 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 2364
  ∧ (l4Total 4 2 20 2000000 12288 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 3852
  ∧ (l4Total 4 2 20 2000000 12288 (fun _ => 0) (fun _ => 0)).cliff = 2268 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [l4Total, l4Trip, l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN,
        czVentN, czTableN]
      decide

theorem gLoop4_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gLoop4"
        [.lit 4, .lit 2, .lit 21, .lit 2000000, .lit 0, .lit 16384, .lit 24576, .lit 28672,
         .lit 12288, .lit 8192] MapExpr.idM) = none :=
  rfl

#print axioms gLoop4_defines
#print axioms gLoop4_resource_is_the_parse
#print axioms gLoop4_elab_cost
#print axioms gLoop4_R_count_parsed
#print axioms gLoop4_R_count_parsed_holds
#print axioms gLoop4_column_is_satisfiable
#print axioms gLoop4_witness_cost_is_nonzero
#print axioms gLoop4_column_is_not_table_blind
#print axioms gLoop4_unelaborated_call_refuses_to_price
#print axioms gToffL4_lookup
#print axioms gMeasL4_lookup
#print axioms gCliffL4_lookup


/-! ## §29 ★★★★★★ `gUnloop3Step` — THE VENT LEDGER'S THIRD AND LAST CALL SITE

★ **THE PRE-FLIGHT WAS RUN FIRST** (2026-08-25):
`--only gUnloop3Step --pin j=2,k=0,W3a=3,W3b=1,ell=2,modulus=3` → **AGREES**,
`165 tried / 162 DISCARDED / 0 undecidable / 3 kept` at `w3 = 2, 3, 4`, all five keys, every point
GROUND and fuel-stable.

★ NINETEEN STATEMENTS — `gLoop4Step`'s THIRTEEN plus SIX: two extra `cxCascade`s (this step
uncomputes BOTH the dlog and the residue address halves, where `gLoop4Step` has one address), three
`when c[…]: X` fixups and one bare `measure`.  Those four are exactly the `+ 3` Cliffords and the
`+ 1` measurement that separate `cliffU3Step`/`measU3Step` from `cliffL4Step`/`measL4Step`.

⚠ AND THE LOOKUP IS AT ADDRESS WIDTH `2*w3`, NOT `w3`.  The two power-product brackets are BOTH
`w3` wide (not `w3//2` and `w3 − w3//2`), so `toffVent(2*w3)` collapses to `2·(2^w3 − w3 − 1)` here
and does not there.  `toffVentN_two_mul` is that step, and it is a THEOREM rather than a `rfl`
because `2*w3/2` and `w3` are DIFFERENT ATOMS to `omega` — a fact that stays invisible until the
final arithmetic fails and reports itself as a counterexample. -/

theorem toffVentN_two_mul (w : Nat) : toffVentN (2 * w) = 2 * (2 ^ w - w - 1) := by
  have h1 : 2 * w / 2 = w := by omega
  have h2 : 2 * w - w = w := by omega
  simp only [toffVentN, h1, h2]
  omega

/-- ★★ **`gUnloop3Step`'s LEDGER**, written at `ell = e + 1` — the block's own `2 ≤ ell`, and the
    same device §26d uses at `f = e + 1`: it is what makes `cliffAdd(ell+1)`'s `14·(e+2) − 15` and
    `cliffCmp(ell+1)`'s `13·(e+2) − 3` honest ℕ subtractions rather than clamped ones, so they are
    written here as `14·e + 13` and `13·e + 23` where they are produced. -/
def u3StepCost (w3 e md tv : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := 7 * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1))
  , toff  := 2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1)
  , cliff := 4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tanf).cliff + (14 * e + 13)
             + 2 * (e + 2) + (2 * popCount md (e + 2) + 14 * (e + 1) + 2) + 3
             + (lookupPPCost (2 * w3) (e + 2) (tv + 2 ^ (2 * w3)) tanf).cliff + (13 * e + 23)
             + 2 * (e + 2)
             + (cliffPPTotalN w3 + cliffPPTotalN w3
                + 3 * czVentN w3 w3 (e + 2) (tv * 4096) tbar)
             + 3 * czVentN w3 w3 (e + 2) ((tv + 2 ^ (2 * w3)) * 4096) tbar
  , meas  := 2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1) }

/-- ★ the `when c[…]: X` fixup, as a leaf.  Three of them in this body. -/
theorem cost_elab_cif_X {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (e q : GExpr) :
    (elabAt gGadgets aenv (f + 2) env (Circ.cif e (Circ.X q))).costN? 0 lenv aenv
      = some { cliff := 1 } := rfl

theorem cost_elab_measure {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (q s : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.measure q s)).costN? 0 lenv aenv
      = some { meas := 1 } := rfl

/-! ### §29a THE PARSE — ⚠ NOT HAND-TRANSCRIBED.  `scripts/ProbeG25TailBody.lean` `repr`-dumps the
parsed `GadgetDef`; this is that dump with `MapExpr.gen (GExpr.var "#i")` written as `MapExpr.idM`,
and the `rfl` below is what checks it back against the parse. -/

theorem gUnloop3Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3Step" = some d
      ∧ d.params = ["w3", "ell", "modulus", "dlogBase", "resBase", "addrBase", "ppBase", "helpBase", "j", "k", "tOff", "rOff", "cb"]
      ∧ d.body =
          Circ.seq (Circ.call "cxCascade" [GExpr.var "w3", GExpr.lit 3, GExpr.add (GExpr.add
            (GExpr.var "dlogBase") (GExpr.mul (GExpr.lit 3) (GExpr.mul (GExpr.var "j")
            (GExpr.var "w3")))) (GExpr.lit 1), GExpr.lit 1, GExpr.add (GExpr.var "addrBase")
            (GExpr.var "w3")] (MapExpr.idM)) (Circ.seq (Circ.call "cxCascade" [GExpr.var "w3",
            GExpr.lit 3, GExpr.add (GExpr.add (GExpr.var "resBase") (GExpr.mul (GExpr.lit 3)
            (GExpr.mul (GExpr.var "k") (GExpr.var "w3")))) (GExpr.lit 1), GExpr.lit 1, GExpr.var
            "addrBase"] (MapExpr.idM)) (Circ.seq (Circ.call "lookupPP" [GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3"), GExpr.add (GExpr.var "ell") (GExpr.lit 1), GExpr.var "addrBase",
            GExpr.var "ppBase", GExpr.var "helpBase", GExpr.lit 3, GExpr.var "tOff", GExpr.var
            "cb"] (MapExpr.idM)) (Circ.seq (Circ.embed (GExpr.var "helpBase") (Circ.call
            "gidneyModAddSub" [GExpr.var "ell", GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb")
            (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul
            (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)] (MapExpr.idM))) (Circ.seq (Circ.call
            "mxDescending" [GExpr.add (GExpr.var "ell") (GExpr.lit 1), GExpr.var "helpBase",
            GExpr.lit 3, GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow
            (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3"))) (GExpr.lit 1)) (GExpr.var "ell")] (MapExpr.idM)) (Circ.seq
            (Circ.embed (GExpr.var "helpBase") (Circ.seq (Circ.CX (GExpr.add (GExpr.mul
            (GExpr.lit 3) (GExpr.var "ell")) (GExpr.lit 1)) (GExpr.add (GExpr.mul (GExpr.lit 3)
            (GExpr.add (GExpr.var "ell") (GExpr.lit 1))) (GExpr.lit 2))) (Circ.seq (Circ.call
            "conditionalAddPNC" [GExpr.add (GExpr.var "ell") (GExpr.lit 1), GExpr.add (GExpr.mul
            (GExpr.lit 3) (GExpr.add (GExpr.var "ell") (GExpr.lit 1))) (GExpr.lit 2), GExpr.var
            "modulus", GExpr.add (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb")
            (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul
            (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var
            "ell"))) (GExpr.lit 1)] (MapExpr.idM)) (Circ.seq (Circ.H (GExpr.add (GExpr.mul
            (GExpr.lit 3) (GExpr.add (GExpr.var "ell") (GExpr.lit 1))) (GExpr.lit 2))) (Circ.seq
            (Circ.measure (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "ell")
            (GExpr.lit 1))) (GExpr.lit 2)) (GExpr.add (GExpr.add (GExpr.add (GExpr.sub
            (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.mul
            (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
            (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var "ell"))) (GExpr.lit 1))
            (GExpr.var "ell"))) (Circ.cif (GExpr.add (GExpr.add (GExpr.add (GExpr.sub (GExpr.sub
            (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1))
            (GExpr.mul (GExpr.lit 2) (GExpr.var "ell"))) (GExpr.lit 1)) (GExpr.var "ell"))
            (Circ.X (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "ell") (GExpr.lit
            1))) (GExpr.lit 2))))))))) (Circ.seq (Circ.cif (GExpr.add (GExpr.add (GExpr.add
            (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2)
            (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2) (GExpr.var
            "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var "ell"))) (GExpr.lit 1))
            (GExpr.var "ell")) (Circ.X (GExpr.add (GExpr.add (GExpr.var "helpBase") (GExpr.mul
            (GExpr.lit 3) (GExpr.add (GExpr.var "ell") (GExpr.lit 1)))) (GExpr.lit 2))))
            (Circ.seq (Circ.cif (GExpr.add (GExpr.var "cb") (GExpr.var "rOff")) (Circ.X
            (GExpr.add (GExpr.add (GExpr.var "helpBase") (GExpr.mul (GExpr.lit 3) (GExpr.add
            (GExpr.var "ell") (GExpr.lit 1)))) (GExpr.lit 2)))) (Circ.seq (Circ.measure
            (GExpr.add (GExpr.add (GExpr.var "helpBase") (GExpr.mul (GExpr.lit 3) (GExpr.add
            (GExpr.var "ell") (GExpr.lit 1)))) (GExpr.lit 2)) (GExpr.add (GExpr.add (GExpr.add
            (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit
            2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2) (GExpr.var
            "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var "ell"))) (GExpr.lit 1))
            (GExpr.var "ell")) (GExpr.lit 1))) (Circ.seq (Circ.cif (GExpr.add (GExpr.add
            (GExpr.add (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow
            (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var "ell")))
            (GExpr.lit 1)) (GExpr.var "ell")) (GExpr.lit 1)) (Circ.X (GExpr.add (GExpr.add
            (GExpr.var "helpBase") (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "ell")
            (GExpr.lit 1)))) (GExpr.lit 2)))) (Circ.seq (Circ.cif (GExpr.add (GExpr.add
            (GExpr.add (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow
            (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var "ell")))
            (GExpr.lit 1)) (GExpr.var "ell")) (GExpr.lit 1)) (Circ.seq (Circ.call "lookupPP"
            [GExpr.mul (GExpr.lit 2) (GExpr.var "w3"), GExpr.add (GExpr.var "ell") (GExpr.lit
            1), GExpr.var "addrBase", GExpr.var "ppBase", GExpr.var "helpBase", GExpr.lit 3,
            GExpr.add (GExpr.var "tOff") (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3"))), GExpr.add (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var
            "cb") (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))))
            (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 3)
            (GExpr.var "ell"))) (GExpr.lit 3)] (MapExpr.idM)) (Circ.seq (Circ.embed (GExpr.var
            "helpBase") (Circ.call "gidneyCompare" [GExpr.add (GExpr.var "ell") (GExpr.lit 1),
            GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul (GExpr.lit 2) (GExpr.sub
            (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
            (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)))) (GExpr.mul (GExpr.lit
            3) (GExpr.var "ell"))) (GExpr.lit 3)] (MapExpr.idM))) (Circ.call "mxDescending"
            [GExpr.add (GExpr.var "ell") (GExpr.lit 1), GExpr.var "helpBase", GExpr.lit 3,
            GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul (GExpr.lit 2) (GExpr.sub
            (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
            (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)))) (GExpr.mul (GExpr.lit
            4) (GExpr.var "ell"))) (GExpr.lit 4)] (MapExpr.idM))))) (Circ.seq (Circ.call
            "powerProduct" [GExpr.var "w3", GExpr.var "addrBase", GExpr.var "ppBase"]
            (MapExpr.idM)) (Circ.seq (Circ.call "powerProduct" [GExpr.var "w3", GExpr.add
            (GExpr.var "addrBase") (GExpr.var "w3"), GExpr.add (GExpr.var "ppBase") (GExpr.pow
            (GExpr.lit 2) (GExpr.var "w3"))] (MapExpr.idM)) (Circ.seq (Circ.forRange "b"
            (GExpr.lit 0) (GExpr.add (GExpr.var "ell") (GExpr.lit 1)) (Circ.cif (GExpr.add
            (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit
            2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2) (GExpr.var
            "w3"))) (GExpr.lit 1)) (GExpr.var "ell")) (GExpr.var "b")) (Circ.call
            "maskedPhaseFlips" [GExpr.var "w3", GExpr.var "w3", GExpr.var "ppBase", GExpr.add
            (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.var "w3")), GExpr.add
            (GExpr.mul (GExpr.var "tOff") (GExpr.lit 4096)) (GExpr.mul (GExpr.var "b")
            (GExpr.pow (GExpr.lit 2) (GExpr.var "w3")))] (MapExpr.idM)))) (Circ.seq
            (Circ.forRange "b" (GExpr.lit 0) (GExpr.add (GExpr.var "ell") (GExpr.lit 1))
            (Circ.cif (GExpr.add (GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul
            (GExpr.lit 2) (GExpr.sub (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit
            2) (GExpr.var "w3"))) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1))))
            (GExpr.mul (GExpr.lit 4) (GExpr.var "ell"))) (GExpr.lit 4)) (GExpr.var "b"))
            (Circ.call "maskedPhaseFlips" [GExpr.var "w3", GExpr.var "w3", GExpr.var "ppBase",
            GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.var "w3")), GExpr.add
            (GExpr.mul (GExpr.add (GExpr.var "tOff") (GExpr.pow (GExpr.lit 2) (GExpr.mul
            (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.lit 4096)) (GExpr.mul (GExpr.var "b")
            (GExpr.pow (GExpr.lit 2) (GExpr.var "w3")))] (MapExpr.idM)))) (Circ.seq (Circ.call
            "powerProductRelease" [GExpr.var "w3", GExpr.var "addrBase", GExpr.var "ppBase",
            GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul (GExpr.lit 2) (GExpr.sub
            (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
            (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)))) (GExpr.mul (GExpr.lit
            5) (GExpr.var "ell"))) (GExpr.lit 5)] (MapExpr.idM)) (Circ.seq (Circ.call
            "powerProductRelease" [GExpr.var "w3", GExpr.add (GExpr.var "addrBase") (GExpr.var
            "w3"), GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.var "w3")),
            GExpr.sub (GExpr.sub (GExpr.add (GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb")
            (GExpr.mul (GExpr.lit 2) (GExpr.sub (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.mul
            (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
            (GExpr.lit 1)))) (GExpr.mul (GExpr.lit 5) (GExpr.var "ell"))) (GExpr.lit 5))
            (GExpr.pow (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.var "w3")) (GExpr.lit 1)]
            (MapExpr.idM)) (Circ.seq (Circ.call "cxCascade" [GExpr.var "w3", GExpr.lit 3,
            GExpr.add (GExpr.add (GExpr.var "resBase") (GExpr.mul (GExpr.lit 3) (GExpr.mul
            (GExpr.var "k") (GExpr.var "w3")))) (GExpr.lit 1), GExpr.lit 1, GExpr.var
            "addrBase"] (MapExpr.idM)) (Circ.call "cxCascade" [GExpr.var "w3", GExpr.lit 3,
            GExpr.add (GExpr.add (GExpr.var "dlogBase") (GExpr.mul (GExpr.lit 3) (GExpr.mul
            (GExpr.var "j") (GExpr.var "w3")))) (GExpr.lit 1), GExpr.lit 1, GExpr.add (GExpr.var
            "addrBase") (GExpr.var "w3")] (MapExpr.idM))))))))))))))))))) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **`gUnloop3Step`'s CIRCUIT HALF, AT ABSTRACT WIDTHS AND TWO REAL TABLES.**

⚠ FUEL FLOOR COMPUTED FROM THE PARSE.  Writing `F₀` for the fuel at the call: the peel puts the
body at `F₀−1`, and a nineteen-statement right-nested `⨾` spine puts statement `i` at `F₀−2−i`
(statements 17 and 18 share `F₀−19`).  The demands are `cxCascade +3`, `lookupPP +16`,
`embed(gidneyModAddSub) +19`, `mxDescending +7`, `embed(backInline) +26`, `cif(X) +2`,
`measure +1`, `cif(cmpBlock) +25`, `powerProduct +7`, `gVent_band +8`, `powerProductRelease +13`.
The BINDING one is the `when` block at `i = 10`: `F₀ − 12 ≥ 25` ⇒ **`F₀ ≥ 37`**.  Not the last
statement, and not the deepest-nested one — the deepest DEMAND at its own depth. -/
theorem gUnloop3Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE elE mdE dbE rbE adE pbE hbE jE kE tE roE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w3v e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv)
    (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 37) eenv
        (Circ.call "gUnloop3Step"
          [wE, elE, mdE, dbE, rbE, adE, pbE, hbE, jE, kE, tE, roE, cbE] mm)).costN? 0 lenv aenv
      = some (u3StepCost w3v e mdv tv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gUnloop3Step_defines
  rw [show f + 37 = f + 36 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 36) eenv hfind
        [wE, elE, mdE, dbE, rbE, adE, pbE, hbE, jE, kE, tE, roE, cbE] hm,
      hparams, hbody,
      show f + 36 = f + 18 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
        from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 32) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 31) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gLookupPP_elab_cost eenv lenv (f + 17) _ _ _ _ _ _ _ _ MapExpr.idM rfl
      (2 * w3v) (e + 2) tv tanf hanf ?_ ?_ ?_ (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_embed eenv lenv (f + 31) _ _ _
      (gidneyModAddSub_elab_cost eenv lenv (f + 13) _ _ MapExpr.idM rfl e ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (mxDescending_elab_cost eenv lenv (f + 24) _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_embed eenv lenv (f + 29) _ _ _
      (backInline_elab_cost eenv lenv (f + 4) _ _ _ _ _ _ _ e mdv ?_ ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_elab_cif_X lenv eenv (f + 27) _ _)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_elab_cif_X lenv eenv (f + 26) _ _)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_elab_measure lenv eenv (f + 26) _ _)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_elab_cif_X lenv eenv (f + 24) _ _)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_cif_body lenv eenv (f + 24) _ _ _
      (cmpBlock_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (2 * w3v) (e + 2) (tv + 2 ^ (2 * w3v)) e tanf hanf ?_ ?_ ?_ (by omega) ?_ ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 17) _ _ _ MapExpr.idM rfl w3v ?_ hw)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 16) _ _ _ MapExpr.idM rfl w3v ?_ hw)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gVent_band_cost eenv lenv (f + 14) _ _ _ _ _ _ _ MapExpr.idM rfl
      (e + 2) w3v w3v (tv * 4096) tbar hbar ?_ ?_ ?_ ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gVent_band_cost eenv lenv (f + 13) _ _ _ _ _ _ _ MapExpr.idM rfl
      (e + 2) w3v w3v ((tv + 2 ^ (2 * w3v)) * 4096) tbar hbar ?_ ?_ ?_ ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 7) _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 6) _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 15) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    (cxCascade_elab_cost eenv lenv (f + 15) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    )))))))))))))))))) ?_
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))).eval _ aenv = 2 * w3v
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, helE]
  · show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv
    simpa using htE
  · show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1
    simpa using helE
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, helE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, helE]
  · show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv
    simpa using hmdE
  · show (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))).eval _ aenv = 2 * w3v
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, helE]
  · show (GExpr.add (.lit (tE.eval eenv aenv))
      (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))))).eval _ aenv
      = tv + 2 ^ (2 * w3v)
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE, htE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, helE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, helE]
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, helE]
  · intro kk
    show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · intro kk
    show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · intro kk
    show (GExpr.add (GExpr.mul (.lit (tE.eval eenv aenv)) (.lit 4096))
      (GExpr.mul (.var "b") (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv))))).eval _ aenv
      = tv * 4096 + kk * 2 ^ w3v
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, beq_self_eq_true, Option.map_some,
      Option.getD_some, hwE, htE, Nat.zero_add]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, helE]
  · intro kk
    show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · intro kk
    show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · intro kk
    show (GExpr.add
        (GExpr.mul (GExpr.add (.lit (tE.eval eenv aenv))
          (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))))) (.lit 4096))
        (GExpr.mul (.var "b") (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv))))).eval _ aenv
      = (tv + 2 ^ (2 * w3v)) * 4096 + kk * 2 ^ w3v
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, beq_self_eq_true, Option.map_some,
      Option.getD_some, hwE, htE, Nat.zero_add]
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · congr 1
    have hlk : 2 * w3v < 2 ^ (2 * w3v) := pp_lt_two_pow (2 * w3v)
    have hlk2 : w3v < 2 ^ w3v := pp_lt_two_pow w3v
    -- ⚠⚠ `e + 1 + 1` AND `e + 2` ARE THE SAME NUMBER AND TWO DIFFERENT ATOMS TO `omega`.
    -- `backInline_elab_cost` answers in `backCost (e+1) mdv`, whose `cliff` reads
    -- `popCount mdv ((e+1) + 1)`; the ledger writes `popCount mdv (e+2)`.  `omega` treats the two
    -- `popCount` applications as unrelated and reports an arithmetic counterexample with BOTH in
    -- its atom list — which names the symptom and not the cause.  This `rfl` is the cause.
    have hpc : popCount mdv (e + 1 + 1) = popCount mdv (e + 2) := rfl
    simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, u3StepCost, cxCascadeCost, mxDescCost,
      compareCost, backCost, ppCost, ppRelCost, lookupPPCost, cliffPPTotalN, hpc, Cost.mk.injEq]
    -- ⚠ THE `rot` FIELD REDUCES TO `True`, WHICH NEITHER `omega` NOR `rfl` PROVES.
    refine ⟨by omega, by omega, by omega, by trivial, by omega⟩

#print axioms gUnloop3Step_defines
#print axioms gUnloop3Step_elab_cost
#print axioms toffVentN_two_mul


/-! ### §29b THE SPEC HALF — three `define`s, the last of them an ELEVEN-summand chain

⚠ EVERY LEAF IS ALREADY `Ctx`-GENERAL.  `cliffLk` (§20), `cliffAdd`/`cliffCmp` (§14/§26),
`cliffBack` (§22), `cliffVent`/`czVent` (§26), `toffLk`/`toffVent` (§21/§26).  Nothing new is
built here; what is built is the ASSEMBLY, and the one thing the assembly needs that `gLoop4Step`'s
did not is `2*w3/2 = w3`. -/

theorem gToffU3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffU3Step") = some ("toffU3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")]))
              (SExpr.mul (.lit 3) (.var "ellW")))
            (.lit 1))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasU3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measU3Step") = some ("measU3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")]))
              (SExpr.mul (.lit 5) (.var "ellW")))
            (.lit 5))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem toffU3Step_app_value (F : Nat) (c : Ctx) (wE elE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hel : SExpr.evalF gDefs (F + 2) c elE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "toffU3Step" [wE, elE])
      = ((2 * (2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev + 1 + 2 * (2 ^ wv - wv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU3Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "toffU3Step" "toffU3Step" [wE, elE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, elE].map
        (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hel]
  have h2w : SExpr.evalF gDefs (F + 1) c1 (SExpr.mul (.lit 2) (.var "wW"))
      = ((2 * wv : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 1) c1 _ _ 2 wv (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hw1])
  refine Eq.trans (evalF_add_nat gDefs (F + 2) c1 _ _
    (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev + 1) (toffVentN (2 * wv))
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev) 1
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1)) (3 * ev)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ (2 * wv) - 2 * wv - 1)
          (evalF_lit_any _ _ _ _) (toffLk_app_value (F + 1) c1 _ (2 * wv) h2w))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 3 ev (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, he1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ (2 * wv) h2w)) ?_
  rw [toffVentN_two_mul]

theorem measU3Step_app_value (F : Nat) (c : Ctx) (wE elE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hel : SExpr.evalF gDefs (F + 2) c elE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "measU3Step" [wE, elE])
      = ((2 * (2 ^ (2 * wv) - 2 * wv - 1) + 5 * ev + 5 + 2 * (2 ^ wv - wv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasU3Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "measU3Step" "measU3Step" [wE, elE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, elE].map
        (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hel]
  have h2w : SExpr.evalF gDefs (F + 1) c1 (SExpr.mul (.lit 2) (.var "wW"))
      = ((2 * wv : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 1) c1 _ _ 2 wv (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hw1])
  refine Eq.trans (evalF_add_nat gDefs (F + 2) c1 _ _
    (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 5 * ev + 5) (toffVentN (2 * wv))
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 5 * ev) 5
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1)) (5 * ev)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ (2 * wv) - 2 * wv - 1)
          (evalF_lit_any _ _ _ _) (toffLk_app_value (F + 1) c1 _ (2 * wv) h2w))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 5 ev (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, he1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ (2 * wv) h2w)) ?_
  rw [toffVentN_two_mul]

theorem gCliffU3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffU3Step") = some ("cliffU3Step", d)
      ∧ d.params = ["wW", "ellW", "md", "tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.add
                      (SExpr.add
                        (SExpr.add
                          (SExpr.add (SExpr.mul (.lit 4) (.var "wW"))
                            (SExpr.app "cliffLk"
                              [SExpr.mul (.lit 2) (.var "wW"),
                               SExpr.add (.var "ellW") (.lit 1), .var "tOff"]))
                          (SExpr.app "cliffAdd" [SExpr.add (.var "ellW") (.lit 1)]))
                        (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
                      (SExpr.app "cliffBack" [.var "ellW", .var "md"]))
                    (.lit 3))
                  (SExpr.app "cliffLk"
                    [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
                     SExpr.add (.var "tOff")
                       (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))]))
                (SExpr.app "cliffCmp" [SExpr.add (.var "ellW") (.lit 1)]))
              (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
            (SExpr.app "cliffVent"
              [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
               SExpr.mul (.var "tOff") (.lit 4096)]))
          (SExpr.mul (.lit 3)
            (SExpr.app "czVent"
              [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
               SExpr.mul
                 (SExpr.add (.var "tOff")
                   (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))) (.lit 4096)])) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`cliffU3Step(wW, ellW, md, tOff)` — ELEVEN SUMMANDS, TEN NESTED `evalF_add_nat`s, AT
    AN ARBITRARY `Ctx` AND ARBITRARY ARGUMENT `SExpr`s, WITH BOTH TABLES ON `Ctx.arrs`.**

★ THE ANSWER IS `u3StepCost`'s OWN `cliff` FIELD — the very vector §29's `gUnloop3Step_elab_cost`
proves of the elaborated circuit, so the two halves meet on a TERM and not on a transcription.

⚠ WRITTEN AT `ellW = e + 1`, the block's own `2 ≤ ell`.  That is what makes `cliffAdd(ellW+1)`'s
`14·(e+2) − 15` and `cliffCmp(ellW+1)`'s `13·(e+2) − 3` honest ℕ subtractions; both are restated as
`14·e + 13` / `13·e + 23` right where they are produced.

⚠⚠ AND THE ONE STEP `gLoop4Step`'s CHAIN DID NOT NEED: `cliffVent`/`czVent` answer in `nv/2` and
`nv − nv/2`, and here `nv = 2·w3`.  `2*w3/2` is `w3` and `omega` does not know it inside an
exponent, so `hdiv`/`hsub` are rewritten INTO the two answers before they are spent. -/
theorem cliffU3Step_app_value (F : Nat) (c : Ctx) (wE elE mdE tE : SExpr)
    (wv e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 4) c wE = ((wv : ℕ) : ℂ))
    (hel : SExpr.evalF gDefs (F + 4) c elE = (((e + 1 : ℕ)) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 4) c mdE = ((mdv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 4) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "cliffU3Step" [wE, elE, mdE, tE])
      = (((u3StepCost wv e mdv tv tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU3Step_lookup
  have hdiv : 2 * wv / 2 = wv := by omega
  have hsub : 2 * wv - wv = wv := by omega
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "cliffU3Step" "cliffU3Step" [wE, elE, mdE, tE] d hfind,
      hparams, hbody, u3StepCost]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW", "md", "tOff"].zip
        ([wE, elE, mdE, tE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hel]
  have hm1 : c1.lookupVar "md" = ((mdv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  -- the sub-expressions, each at the ONE fuel it is read at
  have h2w3 : SExpr.evalF gDefs (F + 3) c1 (SExpr.mul (.lit 2) (.var "wW"))
      = ((2 * wv : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 3) c1 _ _ 2 wv (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hw1])
  have he3 : SExpr.evalF gDefs (F + 3) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    -- ⚠ `norm_num` PUSHES THE CASTS AND THEN CANNOT CLOSE `↑e + 1 + 1 = ↑e + 2`; the ℕ-level
    -- identity `e + 1 + 1 = e + 2` is `rfl`, so the cast identity is too.  Pushing was the error.
    rfl
  have he4 : SExpr.evalF gDefs (F + 4) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    -- ⚠ `norm_num` PUSHES THE CASTS AND THEN CANNOT CLOSE `↑e + 1 + 1 = ↑e + 2`; the ℕ-level
    -- identity `e + 1 + 1 = e + 2` is `rfl`, so the cast identity is too.  Pushing was the error.
    rfl
  have hcube : SExpr.evalF gDefs (F + 3) c1
      (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))
      = ((tv + 2 ^ (2 * wv) : ℕ) : ℂ) :=
    evalF_add_nat gDefs (F + 3) c1 _ _ tv (2 ^ (2 * wv)) (by rw [evalF_var_any, ht1])
      (evalF_pow_nat gDefs (F + 3) c1 _ _ 2 (2 * wv) (evalF_lit_any _ _ _ _) h2w3)
  have hvent : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffVent"
        [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
         SExpr.mul (.var "tOff") (.lit 4096)])
      = ((cliffPPTotalN wv + cliffPPTotalN wv
            + 3 * czVentN wv wv (e + 2) (tv * 4096) tbar : ℕ) : ℂ) := by
    simpa only [hdiv, hsub] using
      cliffVent_app_value F c1 _ _ _ (2 * wv) (e + 2) (tv * 4096) tbar hbar1 h2w3 he3
        (evalF_mul_nat gDefs (F + 3) c1 _ _ tv 4096 (by rw [evalF_var_any, ht1])
          (evalF_lit_any _ _ _ _))
  have hcz : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "czVent"
        [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
         SExpr.mul (SExpr.add (.var "tOff")
           (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))) (.lit 4096)])
      = ((czVentN wv wv (e + 2) ((tv + 2 ^ (2 * wv)) * 4096) tbar : ℕ) : ℂ) := by
    simpa only [hdiv, hsub] using
      czVent_app_value (F + 1) c1 _ _ _ (2 * wv) (e + 2) ((tv + 2 ^ (2 * wv)) * 4096) tbar hbar1
        h2w3 he3
        (evalF_mul_nat gDefs (F + 3) c1 _ _ (tv + 2 ^ (2 * wv)) 4096 hcube
          (evalF_lit_any _ _ _ _))
  have hback : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "cliffBack" [.var "ellW", .var "md"])
      = ((2 * popCount mdv (e + 1 + 1) + 14 * (e + 1) + 2 : ℕ) : ℂ) :=
    cliffBack_app_value (F + 1) c1 _ _ (e + 1) mdv (by rw [evalF_var_any, he1])
      (by rw [evalF_var_any, hm1])
  have hadd : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffAdd" [SExpr.add (.var "ellW") (.lit 1)])
      = ((14 * e + 13 : ℕ) : ℂ) := by
    have h14 : 14 * (e + 2) - 15 = 14 * e + 13 := by omega
    simpa only [h14] using cliffAdd_app_value (F + 3) c1 _ (e + 2) he3 (by omega)
  have hcmp : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffCmp" [SExpr.add (.var "ellW") (.lit 1)])
      = ((13 * e + 23 : ℕ) : ℂ) := by
    have h13 : 13 * (e + 2) - 3 = 13 * e + 23 := by omega
    simpa only [h13] using cliffCmp_app_value (F + 3) c1 _ (e + 2) he3 (by omega)
  have hpc : popCount mdv (e + 1 + 1) = popCount mdv (e + 2) := rfl
  rw [← hpc]
  exact evalF_add_nat gDefs (F + 4) c1 _ _ _
    (3 * czVentN wv wv (e + 2) ((tv + 2 ^ (2 * wv)) * 4096) tbar)
    (evalF_add_nat gDefs (F + 4) c1 _ _ _
      (cliffPPTotalN wv + cliffPPTotalN wv + 3 * czVentN wv wv (e + 2) (tv * 4096) tbar)
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ (13 * e + 23)
          (evalF_add_nat gDefs (F + 4) c1 _ _ _
            ((lookupPPCost (2 * wv) (e + 2) (tv + 2 ^ (2 * wv)) tanf).cliff)
            (evalF_add_nat gDefs (F + 4) c1 _ _ _ 3
              (evalF_add_nat gDefs (F + 4) c1 _ _ _
                (2 * popCount mdv (e + 1 + 1) + 14 * (e + 1) + 2)
                (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
                  (evalF_add_nat gDefs (F + 4) c1 _ _ _ (14 * e + 13)
                    (evalF_add_nat gDefs (F + 4) c1 _ _ (4 * wv)
                      ((lookupPPCost (2 * wv) (e + 2) tv tanf).cliff)
                      (evalF_mul_nat gDefs (F + 4) c1 _ _ 4 wv (evalF_lit_any _ _ _ _)
                        (by rw [evalF_var_any, hw1]))
                      (cliffLk_app_value F c1 _ _ _ (2 * wv) (e + 2) tv tanf hanf1
                        h2w3 he3 (by rw [evalF_var_any, ht1])))
                    hadd)
                  (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
                hback)
              (evalF_lit_any _ _ _ _))
            (cliffLk_app_value F c1 _ _ _ (2 * wv) (e + 2) (tv + 2 ^ (2 * wv)) tanf hanf1
              h2w3 he3 hcube))
          hcmp)
        (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
      hvent)
    (evalF_mul_nat gDefs (F + 4) c1 _ _ 3
      (czVentN wv wv (e + 2) ((tv + 2 ^ (2 * wv)) * 4096) tbar) (evalF_lit_any _ _ _ _) hcz)

/-! ### §29c ★★★★★★ **`gUnloop3Step` — THE TWENTY-FIRST COLUMN, WELDED** -/

noncomputable def gCtxU3S (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w3", w3), ("ell", ell), ("modulus", modulus), ("tOff", tOff)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxU3S_vars (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w3", ((w3 : ℕ) : ℂ)), ("ell", ((ell : ℕ) : ℂ))
      , ("modulus", ((modulus : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxU3S_arrs (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxU3S]

theorem look_u3w (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "w3" = ((w3 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

theorem look_u3e (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "ell" = ((ell : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

theorem look_u3m (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "modulus" = ((modulus : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

theorem look_u3t (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

qparmspec_def gU3SReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop3Step"

theorem gUnloop3Step_resource_is_the_parse :
    gU3SReq.resource =
      [ (ResKey.toffoli, .app "toffU3Step" [.var "w3", .var "ell"])
      , (ResKey.t, .mul (.lit 7) (.app "toffU3Step" [.var "w3", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measU3Step" [.var "w3", .var "ell"])
      , (ResKey.clifford,
          .app "cliffU3Step" [.var "w3", .var "ell", .var "modulus", .var "tOff"]) ] := rfl

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED, and — as in §26g — **no hypothesis at all on
    the SPEC side**.  Writing `ell = e + 1` is what buys that. -/
theorem gUnloop3Step_R_count_parsed (dim w3 e mdv tv : Nat) (tanf tbar : Nat → Nat) :
    specCostOK gU3SReq gDefs 64 (gCtxU3S dim w3 (e + 1) mdv tv tanf tbar)
      (u3StepCost w3 e mdv tv tanf tbar) := by
  intro key val hmem
  rw [gUnloop3Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF gDefs 64 (gCtxU3S dim w3 (e + 1) mdv tv tanf tbar)
      (.app "toffU3Step" [.var "w3", .var "ell"])
      = (((u3StepCost w3 e mdv tv tanf tbar).toff : ℕ) : ℂ) := by
    simp only [u3StepCost]
    exact toffU3Step_app_value 61 _ _ _ w3 (e + 1)
      (by rw [evalF_var_any, look_u3w]) (by rw [evalF_var_any, look_u3e])
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    simp only [u3StepCost]
  · refine toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).rot) ?_
    rw [evalF_lit_any]
    simp [u3StepCost]
  · refine toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).meas) ?_
    simp only [u3StepCost]
    exact measU3Step_app_value 61 _ _ _ w3 (e + 1)
      (by rw [evalF_var_any, look_u3w]) (by rw [evalF_var_any, look_u3e])
  · exact toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).cliff)
      (cliffU3Step_app_value 59 _ _ _ _ _ w3 e mdv tv tanf tbar
        (fun j => (gCtxU3S_arrs dim w3 (e + 1) mdv tv tanf tbar j).1)
        (fun j => (gCtxU3S_arrs dim w3 (e + 1) mdv tv tanf tbar j).2)
        (by rw [evalF_var_any, look_u3w]) (by rw [evalF_var_any, look_u3e])
        (by rw [evalF_var_any, look_u3m]) (by rw [evalF_var_any, look_u3t]))

/-- ★★★★★★ **`gUnloop3Step`'s COLUMN HOLDS** — five keys, on the ELABORATED call, against a real
    `Tanf` AND a real `Tbar`.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only — Gidney 2025 publishes
Toffolis and qubits, and Additions|Lookups|Phaseups|Toffolis; no Clifford, T or measurement column
exists in the paper. -/
theorem gUnloop3Step_R_count_parsed_holds (dim w3v e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (wE elE mdE dbE rbE adE pbE hbE jE kE tE roE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval env aenv = w3v) (helE : elE.eval env aenv = e + 1)
    (hmdE : mdE.eval env aenv = mdv) (htE : tE.eval env aenv = tv)
    (hw : 1 ≤ w3v) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 37) env
        (Circ.call "gUnloop3Step"
          [wE, elE, mdE, dbE, rbE, adE, pbE, hbE, jE, kE, tE, roE, cbE] mm))
      gU3SReq gDefs 64 (gCtxU3S dim w3v (e + 1) mdv tv tanf tbar) :=
  Meaning.SpecCost.intro
    (gUnloop3Step_elab_cost env env off wE elE mdE dbE rbE adE pbE hbE jE kE tE roE cbE mm hm
      w3v e mdv tv tanf tbar hanf hbar hwE helE hmdE htE hw)
    (gUnloop3Step_R_count_parsed dim w3v e mdv tv tanf tbar)

/-! ### §29d ⚠⚠ THE CONTROLS -/

/-- ⚠ ANTI-VACUITY, **INSIDE `gUnloop3Step`'s OWN `requires`**, at the pre-flight's own first kept
    point (`w3=2 ell=2 modulus=3 dlogBase=20480 resBase=4096 addrBase=32768 ppBase=36864
    helpBase=24576 j=2 k=0 tOff=69632 rOff=16384 cb=4096 W3b=1 recTop=28672`, `dim = 131072`).
    All THIRTEEN conjuncts, in source order:

      `2 ≤ ell`                        → `2 ≤ 2`                                   ✓
      `0 < w3`                         → `0 < 2`                                   ✓
      `2 ≤ modulus`                    → `2 ≤ 3`                                   ✓
      `2 ≤ j`                          → `2 ≤ 2`                                   ✓
      `k < W3b`                        → `0 < 1`                                   ✓
      `2*(2^(2*w3)−2*w3−1) + 5*ell + 5 + 2*(2^w3−w3−1) ≤ rOff`
                                       → `22 + 10 + 5 + 2 = 39 ≤ 16384`            ✓
      `dlogBase ≤ helpBase`            → `20480 ≤ 24576`                           ✓
      `helpBase + 3*(ell+2) ≤ addrBase`→ `24576 + 12 = 24588 ≤ 32768`              ✓
      `addrBase + 2*w3 ≤ ppBase`       → `32772 ≤ 36864`                           ✓
      `ppBase + 2^(2*w3) ≤ dim`        → `36864 + 16 = 36880 ≤ 131072`             ✓
      `cb + 2*(2^(2*w3)−2*w3−1) + 5*ell + 5 + 2*(2^w3−w3−1) ≤ recTop`
                                       → `4096 + 39 = 4135 ≤ 28672`                ✓
      `cb + rOff < recTop`             → `4096 + 16384 = 20480 < 28672`            ✓
      `recTop ≤ dim`                   → `28672 ≤ 131072`                          ✓ -/
theorem gUnloop3Step_column_is_satisfiable :
    SpecCost [] [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (0 + 37) []
        (Circ.call "gUnloop3Step"
          [.lit 2, .lit 2, .lit 3, .lit 20480, .lit 4096, .lit 32768, .lit 36864, .lit 24576,
           .lit 2, .lit 0, .lit 69632, .lit 16384, .lit 4096] MapExpr.idM))
      gU3SReq gDefs 64
      (gCtxU3S 131072 2 2 3 69632 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gUnloop3Step_R_count_parsed_holds 131072 2 1 3 69632
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) [] 0
    [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
    (.lit 2) (.lit 2) (.lit 3) (.lit 20480) (.lit 4096) (.lit 32768) (.lit 36864) (.lit 24576)
    (.lit 2) (.lit 0) (.lit 69632) (.lit 16384) (.lit 4096) MapExpr.idM rfl rfl rfl rfl rfl rfl
    rfl (by norm_num)

/-- ★★★★ **THE WITNESS PRICES TO THE PRE-FLIGHT'S OWN VECTOR** — `toffoli 31 · t 217 ·
    clifford 434 · meas 39`, exactly what `ProbeSpecPreflight` measured on the elaborated circuit
    at this point (2026-08-25), by an independent walk in ℚ in another file. -/
theorem gUnloop3Step_witness_cost_is_nonzero :
    u3StepCost 2 1 3 69632 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)
      = { t := 217, toff := 31, cliff := 434, rot := 0, meas := 39 } := by
  simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN, czVentN, czTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **BOTH TABLES LOAD-BEARING, SEPARATELY.**  `Tbar ≡ 0` alone drops `clifford` by `114` —
    the two `3·czVent` bands; `Tanf ≡ 0` alone drops it by `48` — the two `cxTable` terms inside
    the two `lookupPP`s.  TWO DIFFERENT DEFICITS, so a column reading one table through the other's
    channel would not survive this check either.

⚠ RETRACTED: I first wrote `386` and `402` for the two single-table corners by analogy with
`gLoop4Step`'s pattern rather than by computing them.  Both were wrong (`320` and `386`), and the
`386` I guessed for `Tbar ≡ 0` is the value of the OTHER corner — a control that would still have
been a true `∧` of four `decide`s, and still would have been a lie about which table does what. -/
theorem gUnloop3Step_column_is_not_table_blind :
    (u3StepCost 2 1 3 69632 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 434
  ∧ (u3StepCost 2 1 3 69632 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 320
  ∧ (u3StepCost 2 1 3 69632 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 386
  ∧ (u3StepCost 2 1 3 69632 (fun _ => 0) (fun _ => 0)).cliff = 272 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN, czVentN, czTableN]
      decide

theorem gUnloop3Step_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gUnloop3Step"
        [.lit 2, .lit 2, .lit 3, .lit 20480, .lit 4096, .lit 32768, .lit 36864, .lit 24576,
         .lit 2, .lit 0, .lit 69632, .lit 16384, .lit 4096] MapExpr.idM) = none :=
  rfl

#print axioms gUnloop3Step_resource_is_the_parse
#print axioms gUnloop3Step_R_count_parsed
#print axioms gUnloop3Step_R_count_parsed_holds
#print axioms gUnloop3Step_column_is_satisfiable
#print axioms gUnloop3Step_witness_cost_is_nonzero
#print axioms gUnloop3Step_column_is_not_table_blind
#print axioms gUnloop3Step_unelaborated_call_refuses_to_price
#print axioms gToffU3Step_lookup
#print axioms gMeasU3Step_lookup
#print axioms gCliffU3Step_lookup
#print axioms cliffU3Step_app_value

/-! ## §30 ★★★★★★ `gUnloop3` — THE TWENTY-SECOND COLUMN, AND THE FIRST WITH A **REFLECTED** Σ

★ **THE PRE-FLIGHT WAS RUN FIRST** (2026-08-26), and at TWO live points, not one:

    `--only gUnloop3 --pin W3a=3,W3b=2,ell=2,modulus=3,w3=2` → **AGREES**,
      `3 tried / 0 DISCARDED / 0 undecidable / 3 kept`;  toffoli 126 · t 882 · clifford 1844 ·
      rot 0 · meas 164.  Outer loop **1 trip**, so **4** `gUnloop3Step` bodies.
    `--only gUnloop3 --pin W3a=4,W3b=2,ell=2,modulus=3,w3=2` → **AGREES**, `3 / 0 / 0 / 3`;
      toffoli 250 · t 1750 · clifford 3592 · rot 0 · meas 320.  Outer loop **2 trips**, **8** step
      bodies.
    `--zerotables` at `W3a = 3`: clifford **1139**, i.e. the tables carry **705** of the 1844.

⚠⚠ **THE DEGENERATE POINT IS `W3a = 2`, AND IT IS FORBIDDEN HERE.**  `gUnloop3Rounds` runs
`for 0 ≤ u2 < W3a - 2`, so at `W3a = 2` BOTH loop levels run zero trips and every number above
reduces to the ten-statement TAIL alone — the Σs are empty and the `Finset.sum_range_reflect` that
is the whole content of this column is never exercised.  A clearance read there was published once
and retracted.  Both points above have `W3a ≥ 3` on purpose, and
`gUnloop3_column_is_satisfiable` is stated at `W3a = 3`.

★ **THE ONE PIECE OF MATHEMATICS IS A DOUBLE `Finset.sum_range_reflect`, AND IT IS FORCED BY THE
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

★ FIVE GADGETS, ONE COLUMN.  `gUnloop3HalfA`/`HalfB` (a `for` over `gUnloop3Step`, §29) →
`gUnloop3Round` (HalfA ⨾ ventCorrectAt ⨾ accYSwapG ⨾ HalfB) → `gUnloop3Rounds` (a `for` over
`gUnloop3Round`) → `gUnloop3` (Rounds ⨾ a TEN-statement tail).  Every leaf is already priced:
`gUnloop3Step_elab_cost` (§29), `ventCorrectAt_elab_cost`/`accYSwapG_elab_cost`/
`mzDescending_elab_cost`/`cxCascade_elab_cost` (§6/§23), `gPowerProduct_elab_cost`/
`gPowerProductRelease_elab_cost` (§20), `gVent_band_cost` (§25).

⚠ FAITHFULNESS.  Gidney 2025 publishes Toffolis and qubits (`tbl:logical-costs`) and
`Additions|Lookups|Phaseups|Toffolis` (`tbl:subroutine-tallies`) — **there is no Clifford, T or
measurement column anywhere in the paper**.  So `clifford`, `t` and `meas` here are INTERNAL
CONSISTENCY — the elaborated circuit agrees with OUR OWN `resource` line — and are never a claim of
agreement with Gidney.  Only `toffoli` is a paper-facing key. -/

/-! ### §30a THE PARSE PINS — ⚠ NOT HAND-TRANSCRIBED

`scripts/ProbeG25Unloop3.lean` `repr`-dumps the five parsed `GadgetDef`s; these are that dump with
`MapExpr.gen (GExpr.var "#i")` written as `MapExpr.idM`, and the `rfl`s are what check them back.

⚠ THE LONG RECORD-SLOT EXPRESSIONS ARE `∃`-ABSTRACTED, exactly as in §23b, and for the same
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

/-- ⚠ `HalfB`'s CUBE HAS ONE MORE `+ W3b` THAN `HalfA`'s, AND THAT IS THE WHOLE DIFFERENCE IN
    PRICE.  It also carries a `ventA` parameter that this column never reads — see the artifact's
    own note at `70_Gidney2025.prog:1063`: the third vent contributor is in ANOTHER unit's band and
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

★ `sumCost` IS RAIL MATERIAL, NOT A DEFINITION FOR THIS COLUMN.  It is EXACTLY the vector
`cost_call_forRange_sum_bdd` and `cost_forRange_sum_bdd` already conclude with, named so that four
loop levels below can be stated in one line each instead of five. -/

def sumCost (n : Nat) (x : Nat → Cost) : Cost :=
  { t     := ∑ k ∈ Finset.range n, (x k).t
  , toff  := ∑ k ∈ Finset.range n, (x k).toff
  , cliff := ∑ k ∈ Finset.range n, (x k).cliff
  , rot   := ∑ k ∈ Finset.range n, (x k).rot
  , meas  := ∑ k ∈ Finset.range n, (x k).meas }

/-- ★ the table cube `gUnloop3HalfA` hands `gUnloop3Step` at outer trip `u2`, inner trip `k2`.
    ⚠ WRITTEN IN THE CIRCUIT'S OWN, DESCENDING INDEXING — `W3a-1-u2`, `W3b-1-k2`.  Putting the
    reflection in here would hide the very thing this column has to prove. -/
def u3CubeA (w3 W3a W3b tv u2 k2 : Nat) : Nat :=
  tv + 2 * ((W3a - 1 - u2) * (2 * W3b) + W3b - 1 - k2) * 2 ^ (2 * w3)

def u3CubeB (w3 W3a W3b tv u2 k2 : Nat) : Nat :=
  tv + 2 * ((W3a - 1 - u2) * (2 * W3b) + W3b + W3b - 1 - k2) * 2 ^ (2 * w3)

def u3TripA (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat) (u2 k2 : Nat) : Cost :=
  u3StepCost w3 e md (u3CubeA w3 W3a W3b tv u2 k2) tanf tbar

def u3TripB (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat) (u2 k2 : Nat) : Cost :=
  u3StepCost w3 e md (u3CubeB w3 W3a W3b tv u2 k2) tanf tbar

/-- ★ ONE ROUND: `W3b` `HalfA` steps, `ventCorrectAt(ell+1)` = `e+2` Cliffords,
    `accYSwapG(ell+1)` = `3·(e+2)` Cliffords, then `W3b` `HalfB` steps.  The `4·(ell+1)` of
    `cliffU3`'s `(WA-2)*4*(ellW+1)` is those two middle statements and nothing else.

⚠ THE TWO MIDDLE STATEMENTS ARE SUMMED **HERE**, AS `4*(e+2)`, AND THAT IS A TACTIC DECISION WITH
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

/-- ★★ **THE WHOLE `gUnloop3`.**  `Rounds` plus the ten-statement tail, written summand by summand
    in the tail's own execution order so that a reader can put each term against a line of
    `70_Gidney2025.prog:1108-1156`:

      `mzDescending(ell+1)`      `e+2` cliff, `e+2` meas
      the INLINED `mxDescending` `2·(e+2)` cliff, `e+2` meas
      `cxCascade(2·w3)`          `2·w3` cliff
      `powerProduct(w3)` ×2      `2^w3 − w3 − 1` toff and `2^w3` cliff each
      the vent band              `3·czVent(w3,w3,e+2,vC·4096)` cliff
      `powerProductRelease(w3)`×2 `2^w3 − w3 − 1` meas each
      `cxCascade(2·w3)`          `2·w3` cliff -/
def u3Total (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat) : Cost :=
  -- ⚠ THE `t` KEY READS THE TAIL TOO.  Writing `t := Rounds.t` alone was my first version and it
  -- is FALSE: the two tail `powerProduct`s carry `2·7·(2^w3 − w3 − 1)` T, which is `7·toffVent(2·w3)`
  -- — precisely the `7 *` of the spec's `t: 7*toffU3(…)` applied to `toffU3`'s tail summand.  The
  -- `toffoli` key would have been right and the `t` key wrong by exactly a factor on one summand.
  { t     := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).t
             + 2 * (ppCost w3).t
  , toff  := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).toff
             + 2 * (ppCost w3).toff
  , cliff := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).cliff
             + (e + 2) + 2 * (e + 2) + 2 * w3
             + 2 * (ppCost w3).cliff + 3 * czVentN w3 w3 (e + 2) (vC * 4096) tbar
             + 2 * (ppRelCost w3).cliff + 2 * w3
  , rot   := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).rot
  , meas  := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).meas
             + (e + 2) + (e + 2) + 2 * (ppRelCost w3).meas }

/-! ### §30c ⚠⚠ THE DOUBLE REFLECTION — stated once, at `g : Nat → Nat`

★ THIS IS THE ONLY MATHEMATICS IN §30, and it is four lines of Mathlib.  It is stated at a bare
`g : Nat → Nat` rather than at `Cost` because FOUR of the five keys do not read the cube at all
(their Σs collapse to products by `Finset.sum_const`), and the fifth — `clifford` — is the only
place a reflection can be needed.  Stating it at `Cost` would suggest all five keys depend on the
table; they do not, and §30f checks that they do not.

⚠ THE TWO `Finset.sum_congr`s ARE NOT BOOKKEEPING.  `(W3a-1-u2)` and `(W3b-1-k2)` are ℕ MONUS, and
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

/-- ★★ **THE `HalfA` DOUBLE Σ, REFLECTED ONTO THE SPEC'S FORWARD INDEXING.**  ⚠ THE OUTER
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

/-- ★★ **THE `HalfB` DOUBLE Σ.**  ⚠ THE INNER `A` IS `(W3a-1-u2)*(2*W3b) + W3b`, NOT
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

⚠⚠ **THE FUEL FLOOR IS COMPUTED FROM THE PARSED BODY AT EVERY LEVEL, NOT GUESSED AND NOT AN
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

★ THE PRE-FLIGHT INDEPENDENTLY REPORTS `fuel 48, GROUND, fuel-stable` at both live points.  That
is a MEASUREMENT of the same floor by another program, and it agrees. -/

/-- ★ THE INLINED `mxDescending`, AS A BAND.  ⚠ IT IS INLINED IN THE ARTIFACT AND THE ARTIFACT
    SAYS WHY (`70_Gidney2025.prog:1126-1132`): the vent loop further down reads THIS band, and the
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
/-- ★ `gUnloop3HalfA` — `W3b` trips of `gUnloop3Step`, the cube DESCENDING in `k2`.
    ⚠ STATED AT ARBITRARY ARGUMENT `GExpr`s, because this lemma is spent UNDER the `u2` binder of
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
    (hu2E : u2E.eval eenv aenv = u2v) (hw : 1 ≤ w3v) :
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
    ?_ hw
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
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
    hwE, hWaE, hWbE, htE, hu2E, u3CubeA, Nat.zero_add]

set_option maxHeartbeats 1000000 in
/-- ★ `gUnloop3HalfB` — identical to `HalfA` but for the extra `+ W3b` in the cube, which is what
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
    (hu2E : u2E.eval eenv aenv = u2v) (hw : 1 ≤ w3v) :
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
    ?_ hw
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
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
    hwE, hWaE, hWbE, htE, hu2E, u3CubeB, Nat.zero_add]

set_option maxHeartbeats 1000000 in
/-- ★ ONE ROUND.  ⚠ THE `ventCorrectAt` AND THE `accYSwapG` BETWEEN THE TWO HALVES ARE THE ONLY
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
    (hu2E : u2E.eval eenv aenv = u2v) (hw : 1 ≤ w3v) :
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
    (gUnloop3HalfA_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w3v W3av W3bv e mdv tv u2v tanf tbar hanf hbar
      (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v; simpa using hwE)
      (by show (GExpr.lit (WaE.eval eenv aenv)).eval _ aenv = W3av; simpa using hWaE)
      (by show (GExpr.lit (WbE.eval eenv aenv)).eval _ aenv = W3bv; simpa using hWbE)
      (by show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1; simpa using helE)
      (by show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv; simpa using hmdE)
      (by show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv; simpa using htE)
      (by show (GExpr.lit (u2E.eval eenv aenv)).eval _ aenv = u2v; simpa using hu2E) hw)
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
      (by show (GExpr.lit (u2E.eval eenv aenv)).eval _ aenv = u2v; simpa using hu2E) hw)))) ?_
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, helE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, helE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, u3Round,
      ventCorrectCost, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

set_option maxHeartbeats 1000000 in
/-- ★ `gUnloop3Rounds` — `W3a − 2` rounds.  ⚠ AT `W3a = 2` THIS IS THE EMPTY SUM, which is exactly
    why the anti-vacuity witness below is at `W3a = 3` and the header forbids measuring here. -/
theorem gUnloop3Rounds_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WaE WbE elE mdE dbE rbE adE pbE hbE tE vaE roE cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (hWaE : WaE.eval eenv aenv = W3av)
    (hWbE : WbE.eval eenv aenv = W3bv) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv) (hw : 1 ≤ w3v) :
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
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hWaE, Nat.sub_zero]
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
          simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, beq_self_eq_true, Option.map_some,
            Option.getD_some, Nat.zero_add])
      hw


/-! ### §30e `gUnloop3` ITSELF — `Rounds` AND A TEN-STATEMENT TAIL -/

theorem gUnloop3_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "tOff", "ventC", "ventA", "recBase", "cb"]
      ∧ ∃ mzE qE sE cE vcE r1E r2E : GExpr, d.body =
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
            (Circ.forRange "b" (.lit 0) (GExpr.add (.var "ell") (.lit 1))
              (Circ.cif vcE
                (Circ.call "maskedPhaseFlips"
                  [.var "w3", .var "w3", .var "ppBase",
                   GExpr.add (.var "ppBase") (GExpr.pow (.lit 2) (.var "w3")),
                   GExpr.add (GExpr.mul (.var "ventC") (.lit 4096))
                     (GExpr.mul (.var "b") (GExpr.pow (.lit 2) (.var "w3")))] MapExpr.idM)))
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
  ⟨_, rfl, rfl, _, _, _, _, _, _, _, rfl⟩

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **`gUnloop3`'s CIRCUIT HALF.**  Ten statements; fuel `f + 47`, computed in §30d's
    header and independently confirmed by the pre-flight's `fuel 48, GROUND, fuel-stable`.

⚠ THE ARGUMENTS ARE `.lit`s HERE, AND THAT IS §23d's DELIBERATE NARROWING.  `gUnloop3` is called
from `gOnePrime` under no binder of its own, so nothing needs it at arbitrary argument
expressions; the lemmas that ARE spent under a binder — `gUnloop3Step_elab_cost` (§29) and
`gUnloop3Round_elab_cost`/`gUnloop3HalfA_elab_cost`/`_HalfB_` above — are all fully general, and
those are the ones the four loop levels apply. -/
theorem gUnloop3_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv vCv vAv rcv cbv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 47) eenv
        (Circ.call "gUnloop3"
          [.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit vCv, .lit vAv, .lit rcv, .lit cbv] mm)).costN?
            0 lenv aenv
      = some (u3Total w3v W3av W3bv e mdv tv vCv tanf tbar) := by
  obtain ⟨d, hfind, hparams, mzE, qE, sE, cE, vcE, r1E, r2E, hbody⟩ := gUnloop3_defines
  rw [show f + 47 = f + 46 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 46) eenv hfind
        [GExpr.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv,
         .lit abv, .lit pbv, .lit hbv, .lit tv, .lit vCv, .lit vAv, .lit rcv, .lit cbv] hm,
      hparams, hbody,
      show f + 46 = f + 37 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gUnloop3Rounds_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w3v W3av W3bv e mdv tv tanf tbar hanf hbar rfl rfl rfl rfl rfl rfl hw)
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
    (gVent_band_cost eenv lenv (f + 31) _ _ _ _ _ _ _ MapExpr.idM rfl
      (e + 2) w3v w3v (vCv * 4096) tbar hbar rfl (fun _ => rfl) (fun _ => rfl) ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 25) _ _ _ _ MapExpr.idM rfl w3v rfl)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 24) _ _ _ _ MapExpr.idM rfl w3v rfl)
    (cxCascade_elab_cost eenv lenv (f + 34) _ _ _ _ _ MapExpr.idM rfl (2 * w3v) rfl)
    ))))))))) ?_
  · intro kk
    show (GExpr.add (GExpr.mul (.lit vCv) (.lit 4096))
        (GExpr.mul (.var "b") (GExpr.pow (.lit 2) (.lit w3v)))).eval
          (("b", (GExpr.lit 0).eval eenv aenv + kk) :: eenv) aenv
      = vCv * 4096 + kk * 2 ^ w3v
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, beq_self_eq_true, Option.map_some,
      Option.getD_some, Nat.zero_add]
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, u3Total, mzDescCost,
      mxDescCost, cxCascadeCost, ppCost, ppRelCost, Cost.mk.injEq]
    and_intros <;> first | omega | trivial


/-! ### §30f THE LEDGER REDUCTIONS — and where the reflection is actually SPENT

★ FOUR OF THE FIVE KEYS DO NOT SEE THE CUBE.  `u3StepCost`'s `t`, `toff`, `rot` and `meas` fields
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

/-- ★ the `t` key is `7 ×` the `toffoli` key, SUMMAND BY SUMMAND — including the tail's. -/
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
/-- ★★★★★★ **THE CLIFFORD KEY, WITH BOTH REFLECTIONS SPENT.**  ⚠ THE HYPOTHESES `2 ≤ W3a` AND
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
        + (cliffPPTotalN w3 + cliffPPTotalN w3
           + 3 * czVentN w3 w3 (e + 1 + 1) (vC * 4096) tbar) := by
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
  -- ⚠ `Finset.sum_add_distrib` IS AN EQUATION, NOT A BOUND.  A `≤` here would make the column
  -- true and untestable; the two constant statements of each round have to come OUT of the sum
  -- exactly, which is what turns them into `(W3a-2) * …` and matches `cliffU3`'s own factor.
  simp only [u3Total, sumCost, u3Round, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  rw [hA, hB]
  -- ⚠⚠ `e + 1 + 1` AND `e + 2` ARE THE SAME NUMBER AND TWO DIFFERENT ATOMS TO `omega`.  MEASURED:
  -- without this line the failure report lists `↑(W3a-2) * ↑(3*(e+1+1))` and `↑(W3a-2) * ↑(3*(e+2))`
  -- as SEPARATE atoms `d` and `l`, and `czVentN … (e+1+1)` and `czVentN … (e+2)` as `i` and `m` —
  -- a counterexample that reads as an arithmetic failure and is nothing of the kind.  `u3Total`
  -- says `e+2` (it is built from `ell = e+1` plus one) and `cliffU3`'s `ellW + 1` says `e+1+1`.
  simp only [show e + 1 + 1 = e + 2 from rfl]
  -- ⚠⚠ THE LEAF COSTS ARE LEFT **FOLDED**, ON PURPOSE.  `omega` does not reduce a structure
  -- projection, so `(ppCost w3).cliff` stays an opaque atom — which is exactly what is wanted:
  -- the identity is then LINEAR in those atoms and `hpp` supplies the one fact relating them.
  -- Unfolding them first (my earlier version) puts `2^w3` and `2^w3 − w3 − 1` into the system and
  -- buys nothing, because the identity never needed to look inside either.
  have hpp : 2 * (ppCost w3).cliff + 2 * (ppRelCost w3).cliff
      = cliffPPTotalN w3 + cliffPPTotalN w3 := by
    simp only [ppCost, ppRelCost, cliffPPTotalN]
    omega
  -- ★ the ONE nonlinear step, and after §30b's `4*(e+2)` it is pure ASSOCIATIVITY.
  have hassoc : (W3a - 2) * (4 * (e + 2)) = (W3a - 2) * 4 * (e + 2) := by ring
  omega

/-! ### §30g THE SPEC HALF — three `define`s, one of them a DOUBLE Σ TWICE OVER -/

qparmspec_def gU3Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop3"

theorem gUnloop3_resource_is_the_parse :
    gU3Req.resource =
      [ (ResKey.toffoli, .app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.t, .mul (.lit 7)
          (.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.clifford, .app "cliffU3"
          [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "tOff",
           .var "ventA", .var "ventC"]) ] := rfl

/-- ★★ EIGHT VARIABLES AND TWO ARRAY CHANNELS.  The eight are exactly the ones the three `U3`
    lines name.  ⚠ `ventA` IS AMONG THEM AND IS DEAD — `cliffU3` takes it as a parameter and never
    uses it (`70_Gidney2025.prog:163-168`).  It is carried here anyway, because dropping it from
    the context would make this column's `resource` line stop being the PARSE. -/
noncomputable def gCtxU3 (dim w3 W3a W3b ell modulus tOff ventA ventC : Nat)
    (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", modulus),
       ("tOff", tOff), ("ventA", ventA), ("ventC", ventC)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxU3_vars (dim w3 W3a W3b ell md tOff vA vC : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3 dim w3 W3a W3b ell md tOff vA vC tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w3", ((w3 : ℕ) : ℂ)), ("W3a", ((W3a : ℕ) : ℂ))
      , ("W3b", ((W3b : ℕ) : ℂ)), ("ell", ((ell : ℕ) : ℂ)), ("modulus", ((md : ℕ) : ℂ))
      , ("tOff", ((tOff : ℕ) : ℂ)), ("ventA", ((vA : ℕ) : ℂ))
      , ("ventC", ((vC : ℕ) : ℂ)) ] := rfl

theorem gCtxU3_arrs (dim w3 W3a W3b ell md tOff vA vC : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxU3 dim w3 W3a W3b ell md tOff vA vC tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxU3 dim w3 W3a W3b ell md tOff vA vC tanf tbar).lookupArr "Tbar" j
      = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxU3]

theorem gToffU3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffU3") = some ("toffU3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.mul
            (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.lit 2)) (.var "WB"))
            (SExpr.app "toffU3Step" [.var "wW", .var "ellW"]))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasU3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measU3") = some ("measU3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.mul
              (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.lit 2)) (.var "WB"))
              (SExpr.app "measU3Step" [.var "wW", .var "ellW"]))
            (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ `cliffU3` TAKES EIGHT PARAMETERS AND USES SEVEN.  `vA` appears in the parameter list and
    NOWHERE in the body — that is the artifact's own recorded finding, not a transcription slip,
    and this `rfl` is what makes the claim checkable. -/
theorem gCliffU3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffU3") = some ("cliffU3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW", "md", "tOff", "vA", "vC"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
                    (SExpr.sum "k" (.var "WB")
                      (SExpr.app "cliffU3Step"
                        [.var "wW", .var "ellW", .var "md",
                         SExpr.add (.var "tOff")
                           (SExpr.mul
                             (SExpr.mul (.lit 2)
                               (SExpr.add
                                 (SExpr.mul (SExpr.add (.var "u") (.lit 2))
                                   (SExpr.mul (.lit 2) (.var "WB")))
                                 (.var "k")))
                             (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
                  (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
                    (SExpr.sum "k" (.var "WB")
                      (SExpr.app "cliffU3Step"
                        [.var "wW", .var "ellW", .var "md",
                         SExpr.add (.var "tOff")
                           (SExpr.mul
                             (SExpr.mul (.lit 2)
                               (SExpr.add
                                 (SExpr.add
                                   (SExpr.mul (SExpr.add (.var "u") (.lit 2))
                                     (SExpr.mul (.lit 2) (.var "WB")))
                                   (.var "WB"))
                                 (.var "k")))
                             (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))]))))
                (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.lit 4))
                  (SExpr.add (.var "ellW") (.lit 1))))
              (SExpr.mul (.lit 3) (SExpr.add (.var "ellW") (.lit 1))))
            (SExpr.mul (.lit 4) (.var "wW")))
          (SExpr.app "cliffVent"
            [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
             SExpr.mul (.var "vC") (.lit 4096)]) :=
  ⟨_, rfl, rfl, rfl⟩


/-! ### §30h THE THREE `U3` LINES, OFF THE PARSE -/

set_option maxHeartbeats 1000000 in
theorem toffU3_evalF (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
        (.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU3_lookup
  set c0 : Ctx := gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "toffU3" "toffU3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWA : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWB : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hell : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  rw [evalF_add_nat gDefs 63 c1 _ _
      ((W3a - 2) * 2 * W3b
        * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1)))
      (toffVentN (2 * w3))
      (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2 * W3b)
        (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1))
        (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2) W3b
          (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) 2
            (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA])
              (evalF_lit_any _ _ _ _))
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hWB]))
        (toffU3Step_app_value 60 c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw])
          (by rw [evalF_var_any, hell])))
      (toffVent_app_value 61 c1 _ (2 * w3)
        (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw])))]
  rw [toffVentN_two_mul, u3Total_toff_eq]

set_option maxHeartbeats 1000000 in
theorem measU3_evalF (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
        (.app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasU3_lookup
  set c0 : Ctx := gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "measU3" "measU3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWA : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWB : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hell : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  rw [evalF_add_nat gDefs 63 c1 _ _
      ((W3a - 2) * 2 * W3b
         * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
       + 2 * (e + 1 + 1))
      (toffVentN (2 * w3))
      (evalF_add_nat gDefs 63 c1 _ _
        ((W3a - 2) * 2 * W3b
          * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1)))
        (2 * (e + 1 + 1))
        (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2 * W3b)
          (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
          (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2) W3b
            (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) 2
              (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA])
                (evalF_lit_any _ _ _ _))
              (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hWB]))
          (measU3Step_app_value 60 c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw])
            (by rw [evalF_var_any, hell])))
        (evalF_mul_nat gDefs 63 c1 _ _ 2 (e + 1 + 1) (evalF_lit_any _ _ _ _)
          (evalF_add_nat gDefs 63 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell])
            (evalF_lit_any _ _ _ _))))
      (toffVent_app_value 61 c1 _ (2 * w3)
        (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw])))]
  rw [toffVentN_two_mul, u3Total_meas_eq]

set_option maxHeartbeats 2000000 in
/-- ★★ **ONE WORKER FOR BOTH DOUBLE Σs.**  `cliffU3`'s two sums differ ONLY in the middle of the
    cube — `(u+2)*(2*WB)` for `HalfA`, `(u+2)*(2*WB) + WB` for `HalfB` — so the `u`-level and
    `k`-level plumbing is written once, and the difference enters as an `SExpr` `midE` together
    with its ℕ value `xtra`.

⚠⚠ AN EARLIER VERSION PARAMETRISED THIS BY A `Bool` AND PUT AN `if` **INSIDE THE `SExpr`**.  It
does not work, and the way it fails is worth recording: `hsum false` leaves
`if false = true then … else …` UNREDUCED inside the `SExpr`, so the `rw` that consumes the result
fails with "did not find an occurrence of the pattern" and then PRINTS a pattern that looks
character-for-character like the goal.  An `SExpr` argument has to be an `SExpr`, not a decision
procedure over one. -/
theorem u3_double_sum_evalF (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat)
    (c1 : Ctx) (midE : SExpr) (xtra : Nat)
    (hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ))
    (hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ))
    (hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ))
    (hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ))
    (hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ))
    (ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hWa : 2 ≤ W3a)
    (hmid : ∀ u k : Nat,
      SExpr.evalF gDefs 62 ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)) midE
        = (((u + 2) * (2 * W3b) + xtra : ℕ) : ℂ)) :
    SExpr.evalF gDefs 63 c1
        (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
          (SExpr.sum "k" (.var "WB")
            (SExpr.app "cliffU3Step"
              [.var "wW", .var "ellW", .var "md",
               SExpr.add (.var "tOff")
                 (SExpr.mul (SExpr.mul (.lit 2) (SExpr.add midE (.var "k")))
                   (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
      = ((∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
            (u3StepCost w3 e md
              (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff : ℕ)
          : ℂ) := by
  refine evalF_sum_fin 63 c1 "u" _ _ (W3a - 2)
    (fun u => ∑ k ∈ Finset.range W3b,
      (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
        tanf tbar).cliff) ?_ ?_
  · rw [evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
      (evalF_lit_any _ _ _ _)]
    exact toN_of_natCast _
  · intro u _
    set c2 : Ctx := c1.withVar "u" ((u : ℕ) : ℂ) with hc2
    have hw2 : c2.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hWB2 : c2.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hWB1]; simp [Ctx.lookupVar]
    have hell2 : c2.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hell1]; simp [Ctx.lookupVar]
    have hmd2 : c2.lookupVar "md" = ((md : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hmd1]; simp [Ctx.lookupVar]
    have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
    refine evalF_sum_fin 63 c2 "k" _ _ W3b
      (fun k => (u3StepCost w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff) ?_ ?_
    · rw [evalF_var_any, hWB2]; exact toN_of_natCast _
    · intro k _
      set c3 : Ctx := c2.withVar "k" ((k : ℕ) : ℂ) with hc3
      have hw3 : c3.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hw2]; simp [Ctx.lookupVar]
      have hell3 : c3.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hell2]; simp [Ctx.lookupVar]
      have hmd3 : c3.lookupVar "md" = ((md : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hmd2]; simp [Ctx.lookupVar]
      have ht3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← ht2]; simp [Ctx.lookupVar]
      have hk3 : c3.lookupVar "k" = ((k : ℕ) : ℂ) := by
        rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
      have hanf3 : ∀ j, c3.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := fun j => hanf1 j
      have hbar3 : ∀ j, c3.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := fun j => hbar1 j
      have hpow : SExpr.evalF gDefs 62 c3
          (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))
          = ((2 ^ (2 * w3) : ℕ) : ℂ) :=
        evalF_pow_nat gDefs 62 c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
          (evalF_mul_nat gDefs 62 c3 _ _ 2 w3 (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hw3]))
      exact cliffU3Step_app_value 58 c3 _ _ _ _ w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar hanf3 hbar3
        (by rw [evalF_var_any, hw3]) (by rw [evalF_var_any, hell3])
        (by rw [evalF_var_any, hmd3])
        (evalF_add_nat gDefs 62 c3 _ _ tv
          (2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
          (by rw [evalF_var_any, ht3])
          (evalF_mul_nat gDefs 62 c3 _ _
            (2 * ((u + 2) * (2 * W3b) + xtra + k)) (2 ^ (2 * w3))
            (evalF_mul_nat gDefs 62 c3 _ _ 2 ((u + 2) * (2 * W3b) + xtra + k)
              (evalF_lit_any _ _ _ _)
              (evalF_add_nat gDefs 62 c3 _ _ ((u + 2) * (2 * W3b) + xtra) k
                (hmid u k) (by rw [evalF_var_any, hk3])))
            hpow))

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **THE CLIFFORD LINE — TWO DOUBLE Σs, EACH OVER A DIFFERENT BLOCK OF CUBES.**

⚠⚠ THE TWO Σs DIFFER ONLY BY `+ WB` INSIDE THE CUBE, and that is the entire content of the
`HalfA`/`HalfB` split.  If the `+ WB` were dropped, this lemma would still be TRUE on `toffoli`,
`t`, `rot` and `meas` — none of them reads the cube — and the column would price `HalfB` at
`HalfA`'s table rows.  §30j's table-not-blind control is what separates the two. -/
theorem cliffU3_evalF (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    SExpr.evalF gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
        (.app "cliffU3"
          [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "tOff",
           .var "ventA", .var "ventC"])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU3_lookup
  set c0 : Ctx := gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "cliffU3" "cliffU3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell",
         SExpr.var "modulus", SExpr.var "tOff", SExpr.var "ventA", SExpr.var "ventC"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW", "md", "tOff", "vA", "vC"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell",
          SExpr.var "modulus", SExpr.var "tOff", SExpr.var "ventA", SExpr.var "ventC"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hvC1 : c1.lookupVar "vC" = ((vC : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by
    rw [hc1, hc0]; exact fun j => (gCtxU3_arrs dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar j).1
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
    rw [hc1, hc0]; exact fun j => (gCtxU3_arrs dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar j).2
  -- ★ the two `midE`s, and their ℕ values.  `HalfA` is `xtra = 0`; `HalfB` is `xtra = W3b`.
  have hmidA : ∀ u k : Nat,
      SExpr.evalF gDefs 62 ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
        = (((u + 2) * (2 * W3b) + 0 : ℕ) : ℂ) := by
    intro u k
    have hu : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "u"
        = ((u : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    simpa using
      evalF_mul_nat gDefs 62 _ _ _ (u + 2) (2 * W3b)
        (evalF_add_nat gDefs 62 _ _ _ u 2 (by rw [evalF_var_any, hu]) (evalF_lit_any _ _ _ _))
        (evalF_mul_nat gDefs 62 _ _ _ 2 W3b (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hWB]))
  have hmidB : ∀ u k : Nat,
      SExpr.evalF gDefs 62 ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.add
            (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
            (.var "WB"))
        = (((u + 2) * (2 * W3b) + W3b : ℕ) : ℂ) := by
    intro u k
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    exact evalF_add_nat gDefs 62 _ _ _ ((u + 2) * (2 * W3b)) W3b
      (by simpa using hmidA u k) (by rw [evalF_var_any, hWB])
  have hSA := u3_double_sum_evalF w3 W3a W3b e md tv tanf tbar c1 _ 0
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidA
  have hSB := u3_double_sum_evalF w3 W3a W3b e md tv tanf tbar c1 _ W3b
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidB
  simp only [Nat.add_zero] at hSA
  have hvent : SExpr.evalF gDefs 63 c1
      (SExpr.app "cliffVent"
        [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
         SExpr.mul (.var "vC") (.lit 4096)])
      = ((cliffPPTotalN w3 + cliffPPTotalN w3
            + 3 * czVentN w3 w3 (e + 1 + 1) (vC * 4096) tbar : ℕ) : ℂ) := by
    have hdiv : 2 * w3 / 2 = w3 := by omega
    have hsub2 : 2 * w3 - w3 = w3 := by omega
    simpa only [hdiv, hsub2] using
      cliffVent_app_value 59 c1 _ _ _ (2 * w3) (e + 1 + 1) (vC * 4096) tbar hbar1
        (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1]))
        (evalF_add_nat gDefs 62 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
          (evalF_lit_any _ _ _ _))
        (evalF_mul_nat gDefs 62 c1 _ _ vC 4096 (by rw [evalF_var_any, hvC1])
          (evalF_lit_any _ _ _ _))
  rw [evalF_add_nat gDefs 63 c1 _ _ _
      (cliffPPTotalN w3 + cliffPPTotalN w3
        + 3 * czVentN w3 w3 (e + 1 + 1) (vC * 4096) tbar)
      (evalF_add_nat gDefs 63 c1 _ _ _ (4 * w3)
        (evalF_add_nat gDefs 63 c1 _ _ _ (3 * (e + 1 + 1))
          (evalF_add_nat gDefs 63 c1 _ _ _ ((W3a - 2) * 4 * (e + 1 + 1))
            (evalF_add_nat gDefs 63 c1 _ _ _ _ hSA hSB)
            (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 4) (e + 1 + 1)
              (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) 4
                (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
                  (evalF_lit_any _ _ _ _))
                (evalF_lit_any _ _ _ _))
              (evalF_add_nat gDefs 63 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
                (evalF_lit_any _ _ _ _))))
          (evalF_mul_nat gDefs 63 c1 _ _ 3 (e + 1 + 1) (evalF_lit_any _ _ _ _)
            (evalF_add_nat gDefs 63 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
              (evalF_lit_any _ _ _ _))))
        (evalF_mul_nat gDefs 63 c1 _ _ 4 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1])))
      hvent]
  rw [u3Total_cliff_eq w3 W3a W3b e md tv vC tanf tbar hWa hWb]

/-! ### §30i ★★★★★★ **`gUnloop3` — THE TWENTY-SECOND COLUMN, WELDED** -/

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.

⚠ THE TWO HYPOTHESES ARE THE BLOCK'S OWN `requires`, CONJUNCTS 3 AND 4 (`2 ≤ W3a`, `0 < W3b`).
They are spent in exactly one place — `u3Total_cliff_eq`, inside the two reflections — and they
are what keeps the ℕ-monus loop indices from clamping.  Saying "no hypothesis" would be false;
saying they are the block's own is the honest form, and `gUnloop3_column_is_satisfiable` checks
both numerically along with the other eleven. -/
theorem gUnloop3_R_count_parsed (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    specCostOK gU3Req gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
      (u3Total w3 W3a W3b e md tv vC tanf tbar) := by
  intro key val hmem
  rw [gUnloop3_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff := toffU3_evalF dim w3 W3a W3b e md tv vA vC tanf tbar hWa
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff,
        u3Total_t_eq]
  · refine toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).rot) ?_
    rw [evalF_lit_any, u3Total_rot_eq]
  · exact toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).meas)
      (measU3_evalF dim w3 W3a W3b e md tv vA vC tanf tbar hWa)
  · exact toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).cliff)
      (cliffU3_evalF dim w3 W3a W3b e md tv vA vC tanf tbar hWa hWb)

/-- ★★★★★★ **`gUnloop3`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, against a REAL `Tanf` AND a REAL `Tbar`, with `W3a − 2` rounds of `2·W3b`
    steps each priced at their OWN table cubes.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits (`tbl:logical-costs`) and `Additions|Lookups|Phaseups|Toffolis`
(`tbl:subroutine-tallies`) — **no Clifford, T or measurement column exists in the paper** — so
those three keys say "the circuit agrees with our own `resource` line", never "the circuit agrees
with Gidney". -/
theorem gUnloop3_R_count_parsed_holds
    (dim w3 W3a W3b e md dbv rbv abv pbv hbv tv vC vA rcv cbv : Nat)
    (tanf tbar : Nat → Nat) (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hw : 1 ≤ w3) (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 47) env
        (Circ.call "gUnloop3"
          [.lit w3, .lit W3a, .lit W3b, .lit (e + 1), .lit md, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit vC, .lit vA, .lit rcv, .lit cbv] mm))
      gU3Req gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar) :=
  Meaning.SpecCost.intro
    (gUnloop3_elab_cost env env off mm hm w3 W3a W3b e md dbv rbv abv pbv hbv tv vC vA rcv cbv
      tanf tbar hanf hbar hw)
    (gUnloop3_R_count_parsed dim w3 W3a W3b e md tv vA vC tanf tbar hWa hWb)


/-! ### §30j ⚠⚠ THE CONTROLS -/

/-- ⚠ ANTI-VACUITY, **INSIDE `gUnloop3`'s OWN `requires`**, at the pre-flight's own first kept
    point at `W3a = 3` (`w3=2 W3a=3 W3b=2 ell=2 modulus=3 dlogBase=0 resBase=12288 helpBase=20480
    addrBase=28672 ppBase=32768 tOff=4096 ventC=2 ventA=2 recBase=16384 cb=8192 recTop=24576`,
    with `D = 2` and `dim = 131072`).  ALL THIRTEEN conjuncts, in source order:

      `2 ≤ ell`                          → `2 ≤ 2`                                    ✓
      `0 < w3`                           → `0 < 2`                                    ✓
      `2 ≤ W3a`                          → `2 ≤ 3`                                    ✓
      `0 < W3b`                          → `0 < 2`                                    ✓
      `2 ≤ modulus`                      → `2 ≤ 3`                                    ✓
      `dlogBase + 3*(D+2) ≤ resBase`     → `0 + 12 = 12 ≤ 12288`                      ✓
      `resBase + 3*(ell+2) ≤ helpBase`   → `12288 + 12 = 12300 ≤ 20480`               ✓
      `helpBase + 3*(ell+2) ≤ addrBase`  → `20480 + 12 = 20492 ≤ 28672`               ✓
      `addrBase + 2*w3 ≤ ppBase`         → `28672 + 4 = 28676 ≤ 32768`                ✓
      `ppBase + 2^(2*w3) ≤ dim`          → `32768 + 16 = 32784 ≤ 131072`              ✓
      `cb + (W3a-2)*(2*W3b*(2*(2^(2*w3)−2*w3−1) + 5*ell + 5 + 2*(2^w3−w3−1)))
          + 2*ell + 2 + 2*(2^w3−w3−1) ≤ recBase`
                                         → `8192 + 1*(4*39) + 4 + 2 + 2 = 8356 ≤ 16384` ✓
      `recBase + (W3a-2)*W3b + 2 ≤ recTop` → `16384 + 2 + 2 = 16388 ≤ 24576`          ✓
      `recTop ≤ dim`                     → `24576 ≤ 131072`                           ✓

⚠⚠ **`W3a = 3`, NOT `2`, AND THAT IS THE POINT OF THIS WITNESS.**  `2 ≤ W3a` is satisfied at
`W3a = 2` as well — and there `gUnloop3Rounds` runs `for 0 ≤ u2 < 0`, BOTH Σs are empty, and the
column reduces to the ten-statement tail.  A witness at `W3a = 2` would satisfy every conjunct
and exercise NONE of the reflection this section exists to prove.  `W3a = 3` gives one round,
four `gUnloop3Step` bodies, and two non-empty double Σs. -/
theorem gUnloop3_column_is_satisfiable :
    SpecCost [] [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (0 + 47) []
        (Circ.call "gUnloop3"
          [.lit 2, .lit 3, .lit 2, .lit 2, .lit 3, .lit 0, .lit 12288, .lit 28672, .lit 32768,
           .lit 20480, .lit 4096, .lit 2, .lit 2, .lit 16384, .lit 8192] MapExpr.idM))
      gU3Req gDefs 64
      (gCtxU3 131072 2 3 2 2 3 4096 2 2
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gUnloop3_R_count_parsed_holds 131072 2 3 2 1 3 0 12288 28672 32768 20480 4096 2 2 16384 8192
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) [] 0
    [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
    MapExpr.idM rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

/-- ★★★★★★ **THE FOUR TABLE-FREE KEYS EQUAL THE PRE-FLIGHT'S OWN MEASUREMENT, AT *ARBITRARY*
    TABLES, AT *TWO* WIDTHS.**

`ProbeSpecPreflight` walks the ELABORATED circuit in ℚ, in another program, by another method.
It reported `toffoli 126 · t 882 · meas 164 · rot 0` at `W3a = 3` and
`toffoli 250 · t 1750 · meas 320 · rot 0` at `W3a = 4`.  `u3Total` — built here out of
`Finset.sum`s over `gUnloop3Step` — gives the same eight numbers, and the `∀ tanf tbar` says the
agreement cannot be an artefact of a lucky table.

★ THE TWO WIDTHS ARE NOT DECORATION.  `W3a = 3` runs ONE round and `W3a = 4` runs TWO, so the
difference `250 − 126 = 124` is exactly one round's `2·W3b = 4` steps at `31` Toffolis each.  A
ledger that had the trip count wrong — the single most likely way to get a reflected loop wrong —
would match at one width and not at two. -/
theorem gUnloop3_witness_table_free_keys (tanf tbar : Nat → Nat) :
    (u3Total 2 3 2 1 3 4096 2 tanf tbar).toff = 126
  ∧ (u3Total 2 3 2 1 3 4096 2 tanf tbar).t = 882
  ∧ (u3Total 2 3 2 1 3 4096 2 tanf tbar).meas = 164
  ∧ (u3Total 2 3 2 1 3 4096 2 tanf tbar).rot = 0
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).toff = 250
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).t = 1750
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).meas = 320
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).rot = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [u3Total_toff_eq, u3Total_t_eq, u3Total_meas_eq, u3Total_rot_eq]
      try decide

/-- ⚠⚠⚠ **BOTH TABLES LOAD-BEARING, SEPARATELY, AND THE TWO DEFICITS ARE DIFFERENT NUMBERS.**
    Zeroing `Tbar` alone drops `clifford` by **513** (the `3·czVent` bands of the four steps plus
    the tail's); zeroing `Tanf` alone drops it by **192** (the `cxTable` terms inside the steps'
    eight `lookupPP`s).  `513 ≠ 192`, so a column that read one table through the other's channel
    would not survive this check; and `513 + 192 = 705`, which is exactly what the both-zero
    corner loses — the two channels enter additively, as they must.

★ **1844 AND 1139 ARE THE PRE-FLIGHT'S OWN TWO NUMBERS.**  `ProbeSpecPreflight` reports
`clifford 1844` with its default tables and `clifford 1139` under `--zerotables`, and its default
tables are `arrFn`'s `(7j+3+5k)%8` — i.e. LITERALLY the two functions below.  Two independent
evaluators, one in ℚ over the elaborated circuit and one in ℕ over this ledger, on the same tables.

⚠ EVERY ONE OF THESE FOUR NUMBERS WAS **MEASURED** by `scripts/ProbeG25Unloop3Cost.lean` and then
written down.  §29d records what happens otherwise: two of its four corners were written "by
analogy" with `gLoop4Step`, both were wrong, and one of the wrong ones was the value of the OTHER
corner — still a true conjunction of `decide`s, still a lie about which table does what. -/
theorem gUnloop3_column_is_not_table_blind :
    (u3Total 2 3 2 1 3 4096 2 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 1844
  ∧ (u3Total 2 3 2 1 3 4096 2 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 1331
  ∧ (u3Total 2 3 2 1 3 4096 2 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 1652
  ∧ (u3Total 2 3 2 1 3 4096 2 (fun _ => 0) (fun _ => 0)).cliff = 1139 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [u3Total, sumCost, u3Round, u3TripA, u3TripB, u3CubeA, u3CubeB, u3StepCost,
        lookupPPCost, cxTableN, cliffPPTotalN, czVentN, czTableN, ppCost, ppRelCost]
      decide

/-- ⚠⚠⚠ **A RETRACTION, AND THE FINDING THAT REPLACED IT.**

I wrote this control as a `≠` — "summing `HalfB` over `HalfA`'s block of cubes gives a DIFFERENT
clifford total, so the `+ WB` is load-bearing numerically" — and **`decide` proved it FALSE.**  The
two blocks give the SAME total, and the cause is not the ledger:

  * `ProbeSpecPreflight.arrFn` is `fun j => (7*j + 3 + 5*k) % 8` — **PERIODIC WITH PERIOD 8**;
  * every table window this column sums is `2^(2*w3) = 16` consecutive rows — **TWO WHOLE PERIODS**;
  * and any two windows of `16` consecutive rows of a period-`8` function have equal sums.

★ **SO THE `+ WB` IS INVISIBLE TO THE PRE-FLIGHT'S OWN DEFAULT TABLES.**  That does not make the
column wrong — `u3_double_reflect_B` carries the `+ WB` symbolically and `cliffU3_evalF` does not
close without it — but it does mean the pre-flight's `AGREES` and
`gUnloop3_column_is_not_table_blind` above are **not evidence** for that part of the cube.  A
`HalfB` mis-summed over `HalfA`'s block would have passed both.  Recorded as an equality, with the
cause named, rather than deleted. -/
theorem gUnloop3_halfB_block_is_invisible_at_period_8_tables :
    (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
       (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + k) * 2 ^ (2 * 2))
         (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff)
    = (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
         (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + 2 + k) * 2 ^ (2 * 2))
           (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff) := by
  simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN, czVentN, czTableN]
  decide

/-- ★★★ **AND HERE IS A TABLE THAT DOES SEE IT.**  `fun j => (j / 64) % 8` is constant on each
    block of 64 consecutive rows, so the two windows — one based at `4352`, one at `4416`, which
    are `64` apart — read DIFFERENT constants.  The two blocks then price differently, which is
    what says the ledger really does distinguish `HalfA`'s cubes from `HalfB`'s.

⚠ THIS IS THE CONTROL THE PERIOD-8 TABLE COULD NOT BE.  It is also a standing note about the
pre-flight: a `resource` line that reads the wrong cube WITHIN a `2^(2*w3)`-aligned window cannot
be caught by `--zerotables` either, because zeroing a table removes both windows at once. -/
theorem gUnloop3_halfB_block_is_visible_at_a_coarse_table :
    (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
       (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + k) * 2 ^ (2 * 2))
         (fun j => (j / 64) % 8) (fun j => (7 * j + 8) % 8)).cliff)
    ≠ (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
         (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + 2 + k) * 2 ^ (2 * 2))
           (fun j => (j / 64) % 8) (fun j => (7 * j + 8) % 8)).cliff) := by
  simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN, czVentN, czTableN]
  decide

theorem gUnloop3_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gUnloop3"
        [.lit 2, .lit 3, .lit 2, .lit 2, .lit 3, .lit 0, .lit 12288, .lit 28672, .lit 32768,
         .lit 20480, .lit 4096, .lit 2, .lit 2, .lit 16384, .lit 8192] MapExpr.idM) = none :=
  rfl

#print axioms gUnloop3HalfA_defines
#print axioms gUnloop3HalfB_defines
#print axioms gUnloop3Round_defines
#print axioms gUnloop3Rounds_defines
#print axioms gUnloop3_defines
#print axioms u3_reflect_inner
#print axioms u3_reflect_outer
#print axioms u3_double_reflect_A
#print axioms u3_double_reflect_B
#print axioms cost_mx_band
#print axioms gUnloop3HalfA_elab_cost
#print axioms gUnloop3HalfB_elab_cost
#print axioms gUnloop3Round_elab_cost
#print axioms gUnloop3Rounds_elab_cost
#print axioms gUnloop3_elab_cost
#print axioms u3Total_toff_eq
#print axioms u3Total_meas_eq
#print axioms u3Total_t_eq
#print axioms u3Total_rot_eq
#print axioms u3Total_cliff_eq
#print axioms gUnloop3_resource_is_the_parse
#print axioms gToffU3_lookup
#print axioms gMeasU3_lookup
#print axioms gCliffU3_lookup
#print axioms toffU3_evalF
#print axioms measU3_evalF
#print axioms cliffU3_evalF
#print axioms gUnloop3_R_count_parsed
#print axioms gUnloop3_R_count_parsed_holds
#print axioms gUnloop3_column_is_satisfiable
#print axioms gUnloop3_witness_table_free_keys
#print axioms gUnloop3_column_is_not_table_blind
#print axioms gUnloop3_halfB_block_is_invisible_at_period_8_tables
#print axioms gUnloop3_halfB_block_is_visible_at_a_coarse_table
#print axioms gUnloop3_unelaborated_call_refuses_to_price

end FormalRV.Audit.Gidney2025.ResourceProof
