/-
  FormalRV.Audit.Gidney2025.Resource.Program — §33: **`gidney2025`, THE TWENTY-FIFTH COLUMN —
  THE WHOLE-PROGRAM COLUMN.**

  §33a ⚠ THE SUBJECT IS NOT A `Circ.call` — the program's body is a `.seq`, so the weld is stated
  against the elaborated PROGRAM, not against a call that does not exist; §33b the six
  `Ctx`-general value lemmas this column needs; §33c the ledger and the circuit half; §33d the
  parsed `resource` line, the context and the block; §33e the weld; §33f ⚠⚠ the controls, AND THE
  ONE PRECONDITION THE ARTIFACT DOES NOT STATE.

  ★ The admissibility of the point this column is welded at is a separate theorem:
  `FormalRV/Audit/Gidney2025/ResourceWitnessAdmissible.lean`, which turned a Python measurement
  into a proof stated against the parse so it cannot rot.

  Split out of `Gidney2025/ResourceProof.lean` on 2026-08-26; content byte-identical.

  ⚠ THE `private` KEYWORD WAS DROPPED FROM 36 HELPER LEMMAS ACROSS THE LANE, AND FROM NOTHING
  ELSE.  Seventeen of them are spent across what are now module boundaries (`qft_*` by §33,
  `l2_*`/`u2_*`/`l3Total_*` by §31, `evalF_sum_fin` by §30/§31/§32/§33), and a `private` cannot
  cross one.  THE SPLIT IS WHAT MADE THOSE CROSSINGS VISIBLE — inside one 17,101-line file they
  were invisible.  Every statement and every proof is unchanged.
-/
import FormalRV.Audit.Gidney2025.Resource.Approx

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

/-! ### §33a THE SUBJECT IS NOT A `Circ.call`

`gidney2025` is a `program` block, so it is ABSENT from `gGadgets`.  The subject is
`elabAt gGadgets aenv 60 env gProgC`, where `gProgC` is `prog_def` — the file's own program
circuit.  ⚠ A future agent must NOT reach for the `.call` shape: there is nothing to find, and
there is therefore no `elab_call_idM` peel at the top.

★ **BUT THE CIRCUIT HALF IS STILL SYMBOLIC HERE, AND THAT IS BETTER THAN GE2021's §24 MANAGED.**
What the missing call peel costs is the ability to SUBSTITUTE the program's parameters; it does not
cost the ability to compose.  The body is a right-nested six-statement `⨾` spine over five calls
and one `for`, and `Grover.cost_seq` runs over it exactly as it does inside a gadget, with the
parameters read off `env` through hypotheses.  So the circuit half below is `∀ env aenv` with value
hypotheses, not a single point. -/

prog_def gProgC from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"

/-- ★ The program is NOT in the gadget environment — `prog_env` binds gadgets only. -/
theorem gidney2025_is_not_a_gadget : GadgetEnv.find gGadgets "gidney2025" = none := rfl

/-- …and the program circuit is not already inlined: it still carries calls before elaboration. -/
theorem gProgC_has_calls : Circ.hasCall gProgC = true := rfl

/-- ★ THE PARSE, `rfl`, off the `repr` dump (`scripts/ProbeG25ProgBody.lean`). -/
def topBody : Circ :=
  Circ.seq
    (Circ.forRange
      "b"
      (GExpr.lit 0)
      (GExpr.var "m")
      (Circ.H
        (GExpr.add
          (GExpr.var "expBase")
          (GExpr.var "b"))))
    (Circ.seq
      (Circ.call
        "gApproxModexp"
        [GExpr.var "top"]
        (MapExpr.idM))
      (Circ.seq
        (Circ.call
          "mzDescending"
          [GExpr.add
             (GExpr.var "f")
             (GExpr.lit 1),
           GExpr.add
             (GExpr.var "accBase")
             (GExpr.lit 1),
           GExpr.lit 3,
           GExpr.add
             (GExpr.var "top")
             (GExpr.add
               (GExpr.add
                 (GExpr.add
                   (GExpr.mul
                     (GExpr.var "P")
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.add
                             (GExpr.add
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
                                   (GExpr.lit 2)))
                               (GExpr.mul
                                 (GExpr.sub
                                   (GExpr.var "D")
                                   (GExpr.var "cl"))
                                 (GExpr.sub
                                   (GExpr.add
                                     (GExpr.var "D")
                                     (GExpr.var "cl"))
                                   (GExpr.lit 2))))
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.add
                                   (GExpr.sub
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "w3")))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.lit 1))
                                   (GExpr.mul
                                     (GExpr.sub
                                       (GExpr.var "W3a")
                                       (GExpr.lit 2))
                                     (GExpr.add
                                       (GExpr.add
                                         (GExpr.mul
                                           (GExpr.var "W3b")
                                           (GExpr.add
                                             (GExpr.sub
                                               (GExpr.pow
                                                 (GExpr.lit 2)
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.var "w3")))
                                               (GExpr.mul
                                                 (GExpr.lit 2)
                                                 (GExpr.var "w3")))
                                             (GExpr.mul
                                               (GExpr.lit 3)
                                               (GExpr.var "ell"))))
                                         (GExpr.var "ell"))
                                       (GExpr.lit 1))))
                                 (GExpr.var "ell"))
                               (GExpr.lit 1)))
                           (GExpr.mul
                             (GExpr.var "W4")
                             (GExpr.sub
                               (GExpr.add
                                 (GExpr.add
                                   (GExpr.add
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.sub
                                         (GExpr.pow
                                           (GExpr.lit 2)
                                           (GExpr.var "w4"))
                                         (GExpr.var "w4")))
                                     (GExpr.mul
                                       (GExpr.lit 5)
                                       (GExpr.var "f")))
                                   (GExpr.pow
                                     (GExpr.lit 2)
                                     (GExpr.div
                                       (GExpr.var "w4")
                                       (GExpr.lit 2))))
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.sub
                                     (GExpr.var "w4")
                                     (GExpr.div
                                       (GExpr.var "w4")
                                       (GExpr.lit 2)))))
                               (GExpr.var "w4"))))
                         (GExpr.add
                           (GExpr.add
                             (GExpr.add
                               (GExpr.mul
                                 (GExpr.sub
                                   (GExpr.var "W3a")
                                   (GExpr.lit 2))
                                 (GExpr.mul
                                   (GExpr.mul
                                     (GExpr.lit 2)
                                     (GExpr.var "W3b"))
                                   (GExpr.add
                                     (GExpr.add
                                       (GExpr.add
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.sub
                                             (GExpr.sub
                                               (GExpr.pow
                                                 (GExpr.lit 2)
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.var "w3")))
                                               (GExpr.mul
                                                 (GExpr.lit 2)
                                                 (GExpr.var "w3")))
                                             (GExpr.lit 1)))
                                         (GExpr.mul
                                           (GExpr.lit 5)
                                           (GExpr.var "ell")))
                                       (GExpr.lit 5))
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.sub
                                         (GExpr.sub
                                           (GExpr.pow
                                             (GExpr.lit 2)
                                             (GExpr.var "w3"))
                                           (GExpr.var "w3"))
                                         (GExpr.lit 1))))))
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "ell")))
                             (GExpr.lit 2))
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.sub
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.var "w3"))
                                 (GExpr.var "w3"))
                               (GExpr.lit 1)))))
                       (GExpr.mul
                         (GExpr.sub
                           (GExpr.var "D")
                           (GExpr.var "cl"))
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.var "D")
                             (GExpr.var "cl"))
                           (GExpr.lit 2)))))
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
                 (GExpr.var "W1")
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
                   (GExpr.lit 2))))]
          (MapExpr.idM))
        (Circ.seq
          (Circ.call
            "gGradientPrep"
            [GExpr.var "gradBits", GExpr.var "gradBase"]
            (MapExpr.idM))
          (Circ.seq
            (Circ.call
              "gQftMeasure"
              [GExpr.var "expBase",
               GExpr.var "mx",
               GExpr.var "gradBase",
               GExpr.var "gradBits",
               GExpr.add
                 (GExpr.var "top")
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.mul
                             (GExpr.var "P")
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.add
                                   (GExpr.add
                                     (GExpr.add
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
                                           (GExpr.lit 2)))
                                       (GExpr.mul
                                         (GExpr.sub
                                           (GExpr.var "D")
                                           (GExpr.var "cl"))
                                         (GExpr.sub
                                           (GExpr.add
                                             (GExpr.var "D")
                                             (GExpr.var "cl"))
                                           (GExpr.lit 2))))
                                     (GExpr.add
                                       (GExpr.add
                                         (GExpr.add
                                           (GExpr.sub
                                             (GExpr.sub
                                               (GExpr.pow
                                                 (GExpr.lit 2)
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.var "w3")))
                                               (GExpr.mul
                                                 (GExpr.lit 2)
                                                 (GExpr.var "w3")))
                                             (GExpr.lit 1))
                                           (GExpr.mul
                                             (GExpr.sub
                                               (GExpr.var "W3a")
                                               (GExpr.lit 2))
                                             (GExpr.add
                                               (GExpr.add
                                                 (GExpr.mul
                                                   (GExpr.var "W3b")
                                                   (GExpr.add
                                                     (GExpr.sub
                                                       (GExpr.pow
                                                         (GExpr.lit 2)
                                                         (GExpr.mul
                                                           (GExpr.lit 2)
                                                           (GExpr.var "w3")))
                                                       (GExpr.mul
                                                         (GExpr.lit 2)
                                                         (GExpr.var "w3")))
                                                     (GExpr.mul
                                                       (GExpr.lit 3)
                                                       (GExpr.var "ell"))))
                                                 (GExpr.var "ell"))
                                               (GExpr.lit 1))))
                                         (GExpr.var "ell"))
                                       (GExpr.lit 1)))
                                   (GExpr.mul
                                     (GExpr.var "W4")
                                     (GExpr.sub
                                       (GExpr.add
                                         (GExpr.add
                                           (GExpr.add
                                             (GExpr.mul
                                               (GExpr.lit 2)
                                               (GExpr.sub
                                                 (GExpr.pow
                                                   (GExpr.lit 2)
                                                   (GExpr.var "w4"))
                                                 (GExpr.var "w4")))
                                             (GExpr.mul
                                               (GExpr.lit 5)
                                               (GExpr.var "f")))
                                           (GExpr.pow
                                             (GExpr.lit 2)
                                             (GExpr.div
                                               (GExpr.var "w4")
                                               (GExpr.lit 2))))
                                         (GExpr.pow
                                           (GExpr.lit 2)
                                           (GExpr.sub
                                             (GExpr.var "w4")
                                             (GExpr.div
                                               (GExpr.var "w4")
                                               (GExpr.lit 2)))))
                                       (GExpr.var "w4"))))
                                 (GExpr.add
                                   (GExpr.add
                                     (GExpr.add
                                       (GExpr.mul
                                         (GExpr.sub
                                           (GExpr.var "W3a")
                                           (GExpr.lit 2))
                                         (GExpr.mul
                                           (GExpr.mul
                                             (GExpr.lit 2)
                                             (GExpr.var "W3b"))
                                           (GExpr.add
                                             (GExpr.add
                                               (GExpr.add
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.sub
                                                     (GExpr.sub
                                                       (GExpr.pow
                                                         (GExpr.lit 2)
                                                         (GExpr.mul
                                                           (GExpr.lit 2)
                                                           (GExpr.var "w3")))
                                                       (GExpr.mul
                                                         (GExpr.lit 2)
                                                         (GExpr.var "w3")))
                                                     (GExpr.lit 1)))
                                                 (GExpr.mul
                                                   (GExpr.lit 5)
                                                   (GExpr.var "ell")))
                                               (GExpr.lit 5))
                                             (GExpr.mul
                                               (GExpr.lit 2)
                                               (GExpr.sub
                                                 (GExpr.sub
                                                   (GExpr.pow
                                                     (GExpr.lit 2)
                                                     (GExpr.var "w3"))
                                                   (GExpr.var "w3"))
                                                 (GExpr.lit 1))))))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "ell")))
                                     (GExpr.lit 2))
                                   (GExpr.mul
                                     (GExpr.lit 2)
                                     (GExpr.sub
                                       (GExpr.sub
                                         (GExpr.pow
                                           (GExpr.lit 2)
                                           (GExpr.var "w3"))
                                         (GExpr.var "w3"))
                                       (GExpr.lit 1)))))
                               (GExpr.mul
                                 (GExpr.sub
                                   (GExpr.var "D")
                                   (GExpr.var "cl"))
                                 (GExpr.sub
                                   (GExpr.add
                                     (GExpr.var "D")
                                     (GExpr.var "cl"))
                                   (GExpr.lit 2)))))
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
                         (GExpr.var "W1")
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
                     (GExpr.var "f"))
                   (GExpr.lit 1))]
              (MapExpr.idM))
            (Circ.call
              "gQftMeasure"
              [GExpr.add
                 (GExpr.var "expBase")
                 (GExpr.var "mx"),
               GExpr.var "my",
               GExpr.var "gradBase",
               GExpr.var "gradBits",
               GExpr.add
                 (GExpr.var "top")
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.add
                             (GExpr.add
                               (GExpr.mul
                                 (GExpr.var "P")
                                 (GExpr.add
                                   (GExpr.add
                                     (GExpr.add
                                       (GExpr.add
                                         (GExpr.add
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
                                               (GExpr.lit 2)))
                                           (GExpr.mul
                                             (GExpr.sub
                                               (GExpr.var "D")
                                               (GExpr.var "cl"))
                                             (GExpr.sub
                                               (GExpr.add
                                                 (GExpr.var "D")
                                                 (GExpr.var "cl"))
                                               (GExpr.lit 2))))
                                         (GExpr.add
                                           (GExpr.add
                                             (GExpr.add
                                               (GExpr.sub
                                                 (GExpr.sub
                                                   (GExpr.pow
                                                     (GExpr.lit 2)
                                                     (GExpr.mul
                                                       (GExpr.lit 2)
                                                       (GExpr.var "w3")))
                                                   (GExpr.mul
                                                     (GExpr.lit 2)
                                                     (GExpr.var "w3")))
                                                 (GExpr.lit 1))
                                               (GExpr.mul
                                                 (GExpr.sub
                                                   (GExpr.var "W3a")
                                                   (GExpr.lit 2))
                                                 (GExpr.add
                                                   (GExpr.add
                                                     (GExpr.mul
                                                       (GExpr.var "W3b")
                                                       (GExpr.add
                                                         (GExpr.sub
                                                           (GExpr.pow
                                                             (GExpr.lit 2)
                                                             (GExpr.mul
                                                               (GExpr.lit 2)
                                                               (GExpr.var "w3")))
                                                           (GExpr.mul
                                                             (GExpr.lit 2)
                                                             (GExpr.var "w3")))
                                                         (GExpr.mul
                                                           (GExpr.lit 3)
                                                           (GExpr.var "ell"))))
                                                     (GExpr.var "ell"))
                                                   (GExpr.lit 1))))
                                             (GExpr.var "ell"))
                                           (GExpr.lit 1)))
                                       (GExpr.mul
                                         (GExpr.var "W4")
                                         (GExpr.sub
                                           (GExpr.add
                                             (GExpr.add
                                               (GExpr.add
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.sub
                                                     (GExpr.pow
                                                       (GExpr.lit 2)
                                                       (GExpr.var "w4"))
                                                     (GExpr.var "w4")))
                                                 (GExpr.mul
                                                   (GExpr.lit 5)
                                                   (GExpr.var "f")))
                                               (GExpr.pow
                                                 (GExpr.lit 2)
                                                 (GExpr.div
                                                   (GExpr.var "w4")
                                                   (GExpr.lit 2))))
                                             (GExpr.pow
                                               (GExpr.lit 2)
                                               (GExpr.sub
                                                 (GExpr.var "w4")
                                                 (GExpr.div
                                                   (GExpr.var "w4")
                                                   (GExpr.lit 2)))))
                                           (GExpr.var "w4"))))
                                     (GExpr.add
                                       (GExpr.add
                                         (GExpr.add
                                           (GExpr.mul
                                             (GExpr.sub
                                               (GExpr.var "W3a")
                                               (GExpr.lit 2))
                                             (GExpr.mul
                                               (GExpr.mul
                                                 (GExpr.lit 2)
                                                 (GExpr.var "W3b"))
                                               (GExpr.add
                                                 (GExpr.add
                                                   (GExpr.add
                                                     (GExpr.mul
                                                       (GExpr.lit 2)
                                                       (GExpr.sub
                                                         (GExpr.sub
                                                           (GExpr.pow
                                                             (GExpr.lit 2)
                                                             (GExpr.mul
                                                               (GExpr.lit 2)
                                                               (GExpr.var "w3")))
                                                           (GExpr.mul
                                                             (GExpr.lit 2)
                                                             (GExpr.var "w3")))
                                                         (GExpr.lit 1)))
                                                     (GExpr.mul
                                                       (GExpr.lit 5)
                                                       (GExpr.var "ell")))
                                                   (GExpr.lit 5))
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.sub
                                                     (GExpr.sub
                                                       (GExpr.pow
                                                         (GExpr.lit 2)
                                                         (GExpr.var "w3"))
                                                       (GExpr.var "w3"))
                                                     (GExpr.lit 1))))))
                                           (GExpr.mul
                                             (GExpr.lit 2)
                                             (GExpr.var "ell")))
                                         (GExpr.lit 2))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.sub
                                           (GExpr.sub
                                             (GExpr.pow
                                               (GExpr.lit 2)
                                               (GExpr.var "w3"))
                                             (GExpr.var "w3"))
                                           (GExpr.lit 1)))))
                                   (GExpr.mul
                                     (GExpr.sub
                                       (GExpr.var "D")
                                       (GExpr.var "cl"))
                                     (GExpr.sub
                                       (GExpr.add
                                         (GExpr.var "D")
                                         (GExpr.var "cl"))
                                       (GExpr.lit 2)))))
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
                             (GExpr.var "W1")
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
                         (GExpr.var "f"))
                       (GExpr.lit 1))
                     (GExpr.var "mx"))
                   (GExpr.mul
                     (GExpr.sub
                       (GExpr.var "mx")
                       (GExpr.lit 1))
                     (GExpr.sub
                       (GExpr.var "gradBits")
                       (GExpr.lit 1))))]
              (MapExpr.idM))))))

theorem gidney2025_program_is_the_parse : gProgC = topBody := rfl

/-! ### §33b THE SIX `Ctx`-GENERAL VALUE LEMMAS THIS COLUMN NEEDS

⚠⚠ **A `Ctx`-PINNED VALUE LEMMA CANNOT BE SPENT AT A WIDER CONTEXT.**  §17's `toffQft_evalF` /
`measQft_evalF` / `cliffQft_evalF` are stated at `gCtxQ` and at the argument `SExpr`s `.var "w"` /
`.var "g"`; the program's `resource` line reads `toffQft(mx, gradBits)` and `toffQft(my, gradBits)`
at the PROGRAM context.  §32's `toffApprox_evalF` / `measApprox_evalF` / `cliffApprox_evalF` are
pinned to `gCtxAM` for the same reason.  All six are restated here at an arbitrary `Ctx` and
arbitrary argument `SExpr`s, exactly as §27c did for `L1` and §31b for the other ten — and §32's
three then become one-line instantiations rather than separate proofs. -/

theorem toffQft_app_value (F : Nat) (c : Ctx) (wE gE : SExpr) (wv gv : Nat)
    (hw : SExpr.evalF gDefs F c wE = ((wv : ℕ) : ℂ))
    (hg : SExpr.evalF gDefs F c gE = ((gv : ℕ) : ℂ))
    (hw1 : 1 ≤ wv) (hg1 : 1 ≤ gv) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "toffQft" [wE, gE])
      = (((wv - 1) * (gv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffQft_lookup
  rw [evalF_app_any gDefs F c "toffQft" "toffQft" [wE, gE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["w", "g"].zip ([wE, gE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hg' : c1.lookupVar "g" = ((gv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hg]
  exact evalF_mul_nat gDefs F c1 _ _ _ _
    (evalF_sub_nat gDefs F c1 _ _ wv 1 hw1 (by rw [evalF_var_any, hw']) (evalF_lit_any _ _ _ _))
    (evalF_sub_nat gDefs F c1 _ _ gv 1 hg1 (by rw [evalF_var_any, hg']) (evalF_lit_any _ _ _ _))

theorem measQft_app_value (F : Nat) (c : Ctx) (wE gE : SExpr) (wv gv : Nat)
    (hw : SExpr.evalF gDefs F c wE = ((wv : ℕ) : ℂ))
    (hg : SExpr.evalF gDefs F c gE = ((gv : ℕ) : ℂ))
    (hw1 : 1 ≤ wv) (hg1 : 1 ≤ gv) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "measQft" [wE, gE])
      = ((wv + (wv - 1) * (gv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasQft_lookup
  rw [evalF_app_any gDefs F c "measQft" "measQft" [wE, gE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["w", "g"].zip ([wE, gE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hg' : c1.lookupVar "g" = ((gv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hg]
  exact evalF_add_nat gDefs F c1 _ _ wv _ (by rw [evalF_var_any, hw'])
    (evalF_mul_nat gDefs F c1 _ _ _ _
      (evalF_sub_nat gDefs F c1 _ _ wv 1 hw1 (by rw [evalF_var_any, hw']) (evalF_lit_any _ _ _ _))
      (evalF_sub_nat gDefs F c1 _ _ gv 1 hg1 (by rw [evalF_var_any, hg']) (evalF_lit_any _ _ _ _)))

set_option maxHeartbeats 1000000 in
/-- ★★★★★ `cliffQft(w, g)` at an arbitrary `Ctx`.  ⚠ THE `Σ` IS OVER `k < w − 1` AND READS
    `min(g, w − k)` — the REFLECTED index; `qft_cliff_sum` is what turns it into the circuit's
    `min(g, k + 2)`, and that reflection is §17's, not restated here. -/
theorem cliffQft_app_value (F : Nat) (c : Ctx) (wE gE : SExpr) (wv gv : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hg : SExpr.evalF gDefs (F + 2) c gE = ((gv : ℕ) : ℂ))
    (hw1 : 1 ≤ wv) (hg2 : 2 ≤ gv) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cliffQft" [wE, gE])
      = ((wv + ∑ k ∈ Finset.range (wv - 1),
            (2 * (min gv (wv - k) - 1) + (14 * gv - 15)) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffQft_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "cliffQft" "cliffQft" [wE, gE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["w", "g"].zip ([wE, gE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hg' : c1.lookupVar "g" = ((gv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hg]
  refine evalF_add_nat gDefs (F + 2) c1 _ _ wv _ (by rw [evalF_var_any, hw']) ?_
  refine evalF_sum_fin (F + 2) c1 "k" _ _ (wv - 1)
    (fun k => 2 * (min gv (wv - k) - 1) + (14 * gv - 15)) ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 2) c1 _ _ wv 1 hw1 (by rw [evalF_var_any, hw'])
      (evalF_lit_any _ _ _ _)]
    exact toN_of_natCast _
  · intro i hi
    have hwv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "w" = ((wv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hw']; simp [Ctx.lookupVar]
    have hgv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "g" = ((gv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hg']; simp [Ctx.lookupVar]
    have hkv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "k" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    simp only [Finset.mem_range] at hi
    exact cliffGrad_app_value F _ _ _ _ gv wv i (by rw [evalF_var_any, hgv])
      (by rw [evalF_var_any, hwv]) (by rw [evalF_var_any, hkv]) (by omega) hg2 (by omega)

/-! #### §33b-ii THE THREE `Approx` LINES, RE-STATED `Ctx`-GENERAL

⚠ §32's `toffApprox_evalF` / `measApprox_evalF` / `cliffApprox_evalF` are pinned to `gCtxAM`.
These are the same proofs at an arbitrary `Ctx` and an arbitrary argument `SExpr`; ON MERGE the
three §32 wrappers become one-line instantiations of these. -/

set_option maxHeartbeats 1000000 in
theorem toffApprox_app_value (F : Nat) (c : Ctx) (nPE : SExpr)
    (Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v : Nat)
    (tanf tbar : Nat → Nat)
    (hnP : SExpr.evalF gDefs (F + 5) c nPE = ((Pv : ℕ) : ℂ))
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs (F + 6) c (SExpr.app "toffApprox" [nPE])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).toff + tailToffN W1v w1v Dv : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffApprox_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "toffApprox" "toffApprox" [nPE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["nP"].zip ([nPE].map (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hnP1 : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hnP]
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  refine evalF_add_nat gDefs (F + 5) c1 _ _ _ _ ?_
    (toffTail_app_value (F + 1) c1 _ W1v w1v Dv hW1' hw1' hDv' (by omega))
  refine evalF_sum_fin (F + 5) c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).toff) ?_ ?_
  · rw [evalF_var_any, hnP1]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    exact toffOnePrime_app_value F c2 _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      (pAtN j - 1) (pAtN j) (j * psv + o1v) (j * psv + o3cv) (j * psv + o3bv) (j * psv + o4v)
      tanf tbar ((hup "W1" rfl).trans hW1') ((hup "w1" rfl).trans hw1')
      ((hup "D" rfl).trans hDv') ((hup "cl" rfl).trans hcl') ((hup "w3" rfl).trans hw3')
      ((hup "W3a" rfl).trans hWA') ((hup "W3b" rfl).trans hWB') ((hup "ell" rfl).trans hell')
      ((hup "w4" rfl).trans hw4') ((hup "W4" rfl).trans hW4') ((hup "f" rfl).trans hfv')
      (by omega) hcl2 hclD hWa

set_option maxHeartbeats 1000000 in
theorem measApprox_app_value (F : Nat) (c : Ctx) (nPE : SExpr)
    (Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v : Nat)
    (tanf tbar : Nat → Nat)
    (hnP : SExpr.evalF gDefs (F + 5) c nPE = ((Pv : ℕ) : ℂ))
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs (F + 6) c (SExpr.app "measApprox" [nPE])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).meas + tailMeasN W1v w1v Dv : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasApprox_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "measApprox" "measApprox" [nPE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["nP"].zip ([nPE].map (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hnP1 : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hnP]
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  refine evalF_add_nat gDefs (F + 5) c1 _ _ _ _ ?_
    (measTail_app_value (F + 1) c1 _ W1v w1v Dv hW1' hw1' hDv' (by omega))
  refine evalF_sum_fin (F + 5) c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).meas) ?_ ?_
  · rw [evalF_var_any, hnP1]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    exact measOnePrime_app_value F c2 _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      (pAtN j - 1) (pAtN j) (j * psv + o1v) (j * psv + o3cv) (j * psv + o3bv) (j * psv + o4v)
      tanf tbar ((hup "W1" rfl).trans hW1') ((hup "w1" rfl).trans hw1')
      ((hup "D" rfl).trans hDv') ((hup "cl" rfl).trans hcl') ((hup "w3" rfl).trans hw3')
      ((hup "W3a" rfl).trans hWA') ((hup "W3b" rfl).trans hWB') ((hup "ell" rfl).trans hell')
      ((hup "w4" rfl).trans hw4') ((hup "W4" rfl).trans hW4') ((hup "f" rfl).trans hfv')
      (by omega) hcl2 hclD hWa

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ `cliffApprox(nP)` at an arbitrary `Ctx` — the one line that reads the primes. -/
theorem cliffApprox_app_value (F : Nat) (c : Ctx) (nPE : SExpr)
    (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
     psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hnP : SExpr.evalF gDefs (F + 7) c nPE = ((Pv : ℕ) : ℂ))
    (hmb : c.lookupVar "maskBits" = ((mbv : ℕ) : ℂ))
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hmv : c.lookupVar "m" = ((mv : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (htr : c.lookupVar "trunc" = ((trv : ℕ) : ℂ))
    (hps : c.lookupVar "primeStride" = ((psv : ℕ) : ℂ))
    (ho1 : c.lookupVar "offL1" = ((o1v : ℕ) : ℂ))
    (ho3a : c.lookupVar "offL3a" = ((o3av : ℕ) : ℂ))
    (ho3b : c.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ))
    (ho3c : c.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ))
    (ho4 : c.lookupVar "offL4" = ((o4v : ℕ) : ℂ))
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hclbig : 65171 ≤ 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SExpr.evalF gDefs (F + 8) c (SExpr.app "cliffApprox" [nPE])
      = ((((mbv + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                     psv o1v o3bv o3cv o4v tanf tbar).cliff)
            + tailCliffN W1v w1v mv Dv (Pv * psv) tanf tbar : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffApprox_lookup
  rw [show F + 8 = (F + 7) + 1 from rfl,
      evalF_app_any gDefs (F + 7) c "cliffApprox" "cliffApprox" [nPE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["nP"].zip ([nPE].map (fun a => SExpr.evalF gDefs (F + 7) c a))) ++ c.vars } with hc1
  have hnP1 : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hnP]
  have hmb' : c1.lookupVar "maskBits" = ((mbv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hmb
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hmv' : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hmv
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  have htr' : c1.lookupVar "trunc" = ((trv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using htr
  have hps' : c1.lookupVar "primeStride" = ((psv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hps
  have ho1' : c1.lookupVar "offL1" = ((o1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho1
  have ho3a' : c1.lookupVar "offL3a" = ((o3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3a
  have ho3b' : c1.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3b
  have ho3c' : c1.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3c
  have ho4' : c1.lookupVar "offL4" = ((o4v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho4
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  have hT : SExpr.evalF gDefs (F + 6) c1 (SExpr.mul (.var "nP") (.var "primeStride"))
      = (((Pv * psv : ℕ)) : ℂ) :=
    evalF_mul_nat gDefs (F + 6) c1 _ _ Pv psv (by rw [evalF_var_any, hnP1])
      (by rw [evalF_var_any, hps'])
  refine evalF_add_nat gDefs (F + 7) c1 _ _ _ _ ?_
    (cliffTail_app_value (F + 1) c1 _ W1v w1v mv Dv (Pv * psv) tanf tbar hanf1 hbar1
      hW1' hw1' hmv' hDv' hT hD2 hm2)
  refine evalF_add_nat gDefs (F + 7) c1 _ _ _ _ (by rw [evalF_var_any, hmb']) ?_
  refine evalF_sum_fin (F + 7) c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).cliff) ?_ ?_
  · rw [evalF_var_any, hnP1]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    have hupA : ∀ (nm : String) (k : Nat), c2.lookupArr nm k = c1.lookupArr nm k := by
      intro nm k; rw [hc2]; simp [Ctx.withVar, Ctx.lookupArr]
    have hiv : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    exact cliffOnePrime_app_value F c2 _ j W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v (pAtN j - 1) (pAtN j) tanf tbar
      (fun k => (hupA "Tanf" k).trans (hanf1 k)) (fun k => (hupA "Tbar" k).trans (hbar1 k))
      (by rw [evalF_var_any, hiv])
      ((hup "W1" rfl).trans hW1') ((hup "w1" rfl).trans hw1') ((hup "m" rfl).trans hmv')
      ((hup "D" rfl).trans hDv') ((hup "cl" rfl).trans hcl') ((hup "w3" rfl).trans hw3')
      ((hup "W3a" rfl).trans hWA') ((hup "W3b" rfl).trans hWB') ((hup "ell" rfl).trans hell')
      ((hup "w4" rfl).trans hw4') ((hup "W4" rfl).trans hW4') ((hup "f" rfl).trans hfv')
      ((hup "trunc" rfl).trans htr') ((hup "primeStride" rfl).trans hps')
      ((hup "offL1" rfl).trans ho1') ((hup "offL3a" rfl).trans ho3a')
      ((hup "offL3b" rfl).trans ho3b') ((hup "offL3c" rfl).trans ho3c')
      ((hup "offL4" rfl).trans ho4') rfl rfl hD2 hm2 hcl2 hclD
      (lt_of_lt_of_le (by have := pAtN_le j; omega) hclbig) hWa hWb

/-! ### §33c THE LEDGER AND THE CIRCUIT HALF -/

theorem cost_elab_H {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (q : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.H q)).costN? 0 lenv aenv = some { cliff := 1 } := rfl

/-- ★ THE PROGRAM'S FIRST STATEMENT IS `m` HADAMARDS AND NOTHING ELSE — and `m` is read off the
    ELABORATION ENVIRONMENT, not off an argument: the program takes none. -/
theorem cost_H_band {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (mv : Nat)
    (hmv : (GExpr.var "m").eval env aenv = mv) :
    (elabAt gGadgets aenv (f + 2) env
        (Circ.forRange "b" (.lit 0) (.var "m")
          (Circ.H (GExpr.add (.var "expBase") (.var "b"))))).costN? 0 lenv aenv
      = some { cliff := mv } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 1) env "b" (.lit 0) (.var "m") _
    (fun _ => ({ cliff := 1 } : Cost)) mv (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hmv)
    (fun k _ => cost_elab_H lenv _ f _)) ?_
  simp [Cost.mk.injEq]

/-- ★★ `gidney2025` IS SIX STATEMENTS: `m` Hadamards, the whole approximate modexp, the accumulator
    release, the gradient state, and TWO semiclassical QFT read-offs — in exactly the nesting
    `Grover.cost_seq` produces off the right-nested `⨾` spine.

⚠ `mzDescCost (eFv + 2)` IS `mzDescending(f + 1, …)` WITH `f = eFv + 1`.  The `+1` is the
artifact's; the `eFv` shift is ours, and it exists so `1 ≤ f` is carried by the SHAPE rather than
by a hypothesis that could be forgotten. -/
def topCost (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) : Cost :=
  ({ cliff := mv } : Cost)
    + (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3bv o3cv o4v tanf tbar
      + (mzDescCost (eFv + 2)
        + (gradPrepCost (jg + 2)
          + (qftTotal mxv jg + qftTotal myv jg))))

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gidney2025`'s CIRCUIT HALF — AND IT IS SYMBOLIC, NOT AT A POINT.**

⚠⚠ FUEL `f + 60`, FLOOR COMPUTED FROM THE PARSE.  There is NO call peel at the top: the subject is
`prog_def`'s own `Circ`, so the body sits at the fuel given, not one below it.  The right-nested
six-statement spine then puts `s₁` at `F₀−1`, `s₂` at `F₀−2`, `s₃` at `F₀−3`, `s₄` at `F₀−4` and
the LAST TWO — both `gQftMeasure`s — at `F₀−5`.  The six demands are `2`, `58`, `6`, `4`, `24`,
`24`, so the six floors are `3`, **`60`**, `9`, `8`, `29`, `29`.  The maximum is `gApproxModexp`'s
at the SECOND statement — neither the first nor the last.

★ **WHAT THE MISSING PEEL ACTUALLY COSTS.**  It costs the ability to SUBSTITUTE the program's
parameters — there is no `elab_call_idM` to instantiate them.  It does NOT cost the ability to
COMPOSE: `Grover.cost_seq` runs over a `program` body exactly as it does inside a gadget, with the
parameters read off `env` through value hypotheses.  So this half is `∀ env aenv`, and GE2021's
§24 — which states its own program column's circuit half at ONE POINT for this reason — did not
have to. -/
theorem gidney2025_elab_cost {aenv : ArrEnv} (env lenv : VarEnv) (f : Nat)
    (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
     psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hmv : (GExpr.var "m").eval env aenv = mv)
    (hmb : (GExpr.var "maskBits").eval env aenv = mbv)
    (hP : (GExpr.var "P").eval env aenv = Pv)
    (hW1 : (GExpr.var "W1").eval env aenv = W1v)
    (hw1 : (GExpr.var "w1").eval env aenv = w1v)
    (hDv : (GExpr.var "D").eval env aenv = Dv)
    (hcl : (GExpr.var "cl").eval env aenv = clv)
    (hw3 : (GExpr.var "w3").eval env aenv = w3v)
    (hWA : (GExpr.var "W3a").eval env aenv = W3av)
    (hWB : (GExpr.var "W3b").eval env aenv = W3bv)
    (hell : (GExpr.var "ell").eval env aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval env aenv = w4v)
    (hW4 : (GExpr.var "W4").eval env aenv = W4v)
    (hfv : (GExpr.var "f").eval env aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval env aenv = trv)
    (hps : (GExpr.var "primeStride").eval env aenv = psv)
    (ho1 : (GExpr.var "offL1").eval env aenv = o1v)
    (ho3b : (GExpr.var "offL3b").eval env aenv = o3bv)
    (ho3c : (GExpr.var "offL3c").eval env aenv = o3cv)
    (ho4 : (GExpr.var "offL4").eval env aenv = o4v)
    (hmx : (GExpr.var "mx").eval env aenv = mxv)
    (hmy : (GExpr.var "my").eval env aenv = myv)
    (hgb : (GExpr.var "gradBits").eval env aenv = jg + 2)
    (hPm1 : ∀ k, k < Pv → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pAtN k - 1)
    (hPmod : ∀ k, k < Pv → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pAtN k)
    (hw12 : 2 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v) :
    (elabAt gGadgets aenv (f + 60) env gProgC).costN? 0 lenv aenv
      = some (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                psv o1v o3bv o3cv o4v mxv myv jg tanf tbar) := by
  rw [gidney2025_program_is_the_parse]
  simp only [topBody]
  exact FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_H_band lenv env (f + 57) mv hmv)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gApproxModexp_elab_cost env lenv f _ MapExpr.idM rfl
        mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v
        tanf tbar hanf hbar hmb hP hW1 hw1 hmv hDv hcl hw3 hWA hWB hell hw4 hW4 hfv htr hps
        ho1 ho3b ho3c ho4 hPm1 hPmod hw12 hD2 hcl2 hw3p hw4p)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (mzDescending_elab_cost env lenv (f + 51) _ _ _ _ MapExpr.idM rfl (eFv + 2)
          (by show (GExpr.var "f").eval env aenv + 1 = eFv + 2; rw [hfv]))
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (gGradientPrep_elab_cost env lenv (f + 52) _ _ MapExpr.idM rfl (jg + 2) hgb)
          (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
            (gQftMeasure_elab_cost env lenv (f + 31) _ _ _ _ _ MapExpr.idM rfl mxv jg hmx hgb)
            (gQftMeasure_elab_cost env lenv (f + 31) _ _ _ _ _ MapExpr.idM rfl myv jg
              hmy hgb)))))

/-! ### §33d THE PARSED `resource` LINE, THE CONTEXT, AND THE BLOCK -/

/-- ★ PINNED OFF THE PARSE, `rfl`.  ⚠ The `t:` arm is the ONLY one in this file with an `iteCmp`
    at the TOP of an `add`, and the `clifford:` arm is a SEVEN-summand left-associated chain —
    neither shape survives a guessed transcription, which is why this was dumped from
    `qparmspec_def` (`scripts/ProbeG25TopResource.lean`) before it was written. -/
theorem gidney2025_resource_is_the_parse :
    gTopReq.resource =
      [ (ResKey.toffoli,
          .add (.add (.app "toffApprox" [.var "P"])
                     (.app "toffQft" [.var "mx", .var "gradBits"]))
               (.app "toffQft" [.var "my", .var "gradBits"]))
      , (ResKey.t,
          .add (.mul (.lit 7)
                 (.add (.add (.app "toffApprox" [.var "P"])
                             (.app "toffQft" [.var "mx", .var "gradBits"]))
                       (.app "toffQft" [.var "my", .var "gradBits"])))
               (.iteCmp CmpOp.le (.lit 3) (.var "gradBits") (.lit 1) (.lit 0)))
      , (ResKey.rot, .max (.lit 0) (.sub (.var "gradBits") (.lit 3)))
      , (ResKey.meas,
          .add (.add (.add (.add (.app "measApprox" [.var "P"]) (.var "f")) (.lit 1))
                     (.app "measQft" [.var "mx", .var "gradBits"]))
               (.app "measQft" [.var "my", .var "gradBits"]))
      , (ResKey.clifford,
          .add (.add (.add (.add (.add (.add (.add (.var "m")
                                                   (.app "cliffApprox" [.var "P"]))
                                             (.var "f"))
                                       (.lit 1))
                                 (.var "gradBits"))
                           (.min (.var "gradBits") (.lit 2)))
                     (.app "cliffQft" [.var "mx", .var "gradBits"]))
               (.app "cliffQft" [.var "my", .var "gradBits"])) ] := rfl

/-- ★★ TWENTY-FIVE VARIABLES AND TWO ARRAY CHANNELS — every name the five program-level lines
    reach for. -/
noncomputable def gCtxTop (dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [ ("m", mv), ("maskBits", mbv), ("P", Pv), ("W1", W1v), ("w1", w1v), ("D", Dv), ("cl", clv)
      , ("w3", w3v), ("W3a", W3av), ("W3b", W3bv), ("ell", eLv + 1), ("w4", w4v)
      , ("W4", W4v), ("f", eFv + 1), ("trunc", trv), ("primeStride", psv)
      , ("offL1", o1v), ("offL3a", o3av), ("offL3b", o3bv), ("offL3c", o3cv), ("offL4", o4v)
      , ("mx", mxv), ("my", myv), ("gradBits", jg + 2) ] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxTop_vars (dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("m", ((mv : ℕ) : ℂ)), ("maskBits", ((mbv : ℕ) : ℂ))
      , ("P", ((Pv : ℕ) : ℂ)), ("W1", ((W1v : ℕ) : ℂ)), ("w1", ((w1v : ℕ) : ℂ))
      , ("D", ((Dv : ℕ) : ℂ)), ("cl", ((clv : ℕ) : ℂ)), ("w3", ((w3v : ℕ) : ℂ))
      , ("W3a", ((W3av : ℕ) : ℂ)), ("W3b", ((W3bv : ℕ) : ℂ)), ("ell", (((eLv + 1 : ℕ)) : ℂ))
      , ("w4", ((w4v : ℕ) : ℂ)), ("W4", ((W4v : ℕ) : ℂ)), ("f", (((eFv + 1 : ℕ)) : ℂ))
      , ("trunc", ((trv : ℕ) : ℂ)), ("primeStride", ((psv : ℕ) : ℂ))
      , ("offL1", ((o1v : ℕ) : ℂ)), ("offL3a", ((o3av : ℕ) : ℂ)), ("offL3b", ((o3bv : ℕ) : ℂ))
      , ("offL3c", ((o3cv : ℕ) : ℂ)), ("offL4", ((o4v : ℕ) : ℂ))
      , ("mx", ((mxv : ℕ) : ℂ)), ("my", ((myv : ℕ) : ℂ))
      , ("gradBits", (((jg + 2 : ℕ)) : ℂ)) ] := rfl

theorem gCtxTop_arrs (dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar).lookupArr "Tbar" j
      = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxTop]

/-! #### §33d-ii THE FIVE KEYS OF `topCost` -/

theorem topCost_toff (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) :
    (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).toff
      = ((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
            psv o1v o3bv o3cv o4v tanf tbar).toff + tailToffN W1v w1v Dv)
        + (mxv - 1) * (jg + 1) + (myv - 1) * (jg + 1) := by
  simp only [topCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [approxCost_toff, qft_toff_sum, qft_toff_sum]
  omega

theorem topCost_t (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) :
    (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).t
      = 7 * (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
               psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).toff
        + (if 3 ≤ jg + 2 then 1 else 0) := by
  simp only [topCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [approxCost_t, qft_t_sum, qft_t_sum, approxCost_toff, qft_toff_sum, qft_toff_sum]
  split <;> omega

theorem topCost_rot (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) :
    (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).rot = jg + 2 - 3 := by
  simp only [topCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [approxCost_rot, qft_rot_sum, qft_rot_sum]
  omega

theorem topCost_meas (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat)
    (hmx : 1 ≤ mxv) (hmy : 1 ≤ myv) :
    (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).meas
      = (((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             psv o1v o3bv o3cv o4v tanf tbar).meas + tailMeasN W1v w1v Dv)
          + (eFv + 1) + 1)
        + (mxv + (mxv - 1) * (jg + 1)) + (myv + (myv - 1) * (jg + 1)) := by
  simp only [topCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [approxCost_meas, qft_meas_sum, qft_meas_sum,
      qft_meas_total mxv jg hmx, qft_meas_total myv jg hmy]
  omega

theorem topCost_cliff (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat)
    (hmx : 1 ≤ mxv) (hmy : 1 ≤ myv) :
    (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).cliff
      = ((((((mv + ((mbv + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                            psv o1v o3bv o3cv o4v tanf tbar).cliff)
                    + tailCliffN W1v w1v mv Dv (Pv * psv) tanf tbar))
              + (eFv + 1)) + 1) + (jg + 2)) + min (jg + 2) 2)
          + (mxv + ∑ k ∈ Finset.range (mxv - 1),
                     (2 * (min (jg + 2) (mxv - k) - 1) + (14 * (jg + 2) - 15))))
        + (myv + ∑ k ∈ Finset.range (myv - 1),
                   (2 * (min (jg + 2) (myv - k) - 1) + (14 * (jg + 2) - 15))) := by
  simp only [topCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [approxCost_cliff, ← qft_cliff_sum mxv jg hmx, ← qft_cliff_sum myv jg hmy]
  omega

/-- ★ THE `t:` ARM'S `iteCmp`, AT A PLAIN WIDTH.  ⚠ STATED AT `gv`, NOT AT `jg + 2`: with the
    `+2` in the statement `simp [cmpHolds, h]` leaves `3 ≤ ↑jg + 2` over ℝ and does not close.
    §8 got away with the one-liner because its width was a bare variable; this is the same proof
    with the shape restored. -/
theorem evalF_gradBits_ite (c : Ctx) (gv : Nat) (hg : c.lookupVar "gradBits" = ((gv : ℕ) : ℂ)) :
    SExpr.evalF gDefs 64 c (.iteCmp CmpOp.le (.lit 3) (.var "gradBits") (.lit 1) (.lit 0))
      = (((if 3 ≤ gv then 1 else 0 : ℕ)) : ℂ) := by
  rw [evalF_iteCmp', evalF_lit', evalF_var', hg, evalF_lit', evalF_lit']
  by_cases h : 3 ≤ gv <;> simp [cmpHolds, h]

/-! #### §33d-iii ★★★★★★ **THE BLOCK HOLDS OF THE LEDGER** -/

set_option maxHeartbeats 4000000 in
/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.  The block also declares `qubits` — no, it does
    not: `spec gidney2025` writes exactly these five, so for once "five of the nine" costs nothing.

⚠⚠⚠ **EIGHT OF THESE NINE HYPOTHESES *ARE* `spec gidney2025`'s OWN.**  Measured, not assumed:
`2 ≤ cl`, `cl ≤ D`, `2 ≤ W3a`, `1 ≤ mx`, `1 ≤ my` and `W1*w1 < m + w1` are conjuncts of it;
`2 ≤ D` follows from `2 ≤ cl ∧ cl ≤ D`; `0 < W3b` follows from `ell ≤ W3b*w3 ∧ 2 ≤ ell`.  **The one
absent from THIS theorem is `65171 ≤ 2^cl`** — i.e. `pAt(i) − 1 < 2^cl`, which `spec gOnePrime`
states and neither of its two callers does.

⚠⚠ **AND A CORRECTION TO MY OWN FIRST COUNT, WHICH SAID "THE ONE".**  That was right about the
SPEC half and wrong about the COLUMN.  `gidney2025_R_count_parsed_holds` needs two more that this
theorem does not: `Pmod[i] = pAt(i)` and `Pm1[i] = pAt(i) − 1`, on the CIRCUIT side, where the
elaborated program reads the arrays and this ledger reads `pAtN`.  `spec gidney2025`'s `requires`
mentions `Pmod`, `Pm1` and `pAt` **zero** times (grep it).  So the honest number at the top is
**THREE**, not one, and all three are `spec gOnePrime`'s.  Recorded as a correction rather than
edited away, because the first count was published in a commit message. -/
theorem gidney2025_R_count_parsed (dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hclbig : 65171 ≤ 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv)
    (hmx : 1 ≤ mxv) (hmy : 1 ≤ myv) :
    specCostOK gTopReq gDefs 64
      (gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar)
      (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3bv o3cv o4v mxv myv jg tanf tbar) := by
  intro key val hmem
  rw [gidney2025_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  set c0 : Ctx := gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar with hc0
  have hmv0 : c0.lookupVar "m" = ((mv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hmb0 : c0.lookupVar "maskBits" = ((mbv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hP0 : c0.lookupVar "P" = ((Pv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hW10 : c0.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hw10 : c0.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hD0 : c0.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hcl0 : c0.lookupVar "cl" = ((clv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hw30 : c0.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hWA0 : c0.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hWB0 : c0.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hell0 : c0.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hw40 : c0.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hW40 : c0.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hf0 : c0.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have htr0 : c0.lookupVar "trunc" = ((trv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hps0 : c0.lookupVar "primeStride" = ((psv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have ho10 : c0.lookupVar "offL1" = ((o1v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have ho3a0 : c0.lookupVar "offL3a" = ((o3av : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have ho3b0 : c0.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have ho3c0 : c0.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have ho40 : c0.lookupVar "offL4" = ((o4v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hmx0 : c0.lookupVar "mx" = ((mxv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hmy0 : c0.lookupVar "my" = ((myv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hg0 : c0.lookupVar "gradBits" = (((jg + 2 : ℕ)) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hanf0 : ∀ j, c0.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := fun j =>
    (gCtxTop_arrs dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar j).1
  have hbar0 : ∀ j, c0.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := fun j =>
    (gCtxTop_arrs dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar j).2
  -- the three `Approx` values and the four `Qft` values, at fuel 64
  have hAt : SExpr.evalF gDefs 64 c0 (.app "toffApprox" [.var "P"])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).toff + tailToffN W1v w1v Dv : ℕ)) : ℂ) :=
    toffApprox_app_value 58 c0 _ Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3bv o3cv o4v tanf tbar (by rw [evalF_var_any, hP0]) hW10 hw10 hD0 hcl0 hw30
      hWA0 hWB0 hell0 hw40 hW40 hf0 hD2 hcl2 hclD hWa
  have hAm : SExpr.evalF gDefs 64 c0 (.app "measApprox" [.var "P"])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).meas + tailMeasN W1v w1v Dv : ℕ)) : ℂ) :=
    measApprox_app_value 58 c0 _ Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3bv o3cv o4v tanf tbar (by rw [evalF_var_any, hP0]) hW10 hw10 hD0 hcl0 hw30
      hWA0 hWB0 hell0 hw40 hW40 hf0 hD2 hcl2 hclD hWa
  have hAc : SExpr.evalF gDefs 64 c0 (.app "cliffApprox" [.var "P"])
      = ((((mbv + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                     psv o1v o3bv o3cv o4v tanf tbar).cliff)
            + tailCliffN W1v w1v mv Dv (Pv * psv) tanf tbar : ℕ)) : ℂ) :=
    cliffApprox_app_value 56 c0 _ mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hanf0 hbar0 (by rw [evalF_var_any, hP0]) hmb0
      hW10 hw10 hmv0 hD0 hcl0 hw30 hWA0 hWB0 hell0 hw40 hW40 hf0 htr0 hps0 ho10 ho3a0 ho3b0
      ho3c0 ho40 hD2 hm2 hcl2 hclD hclbig hWa hWb
  have hQtx : SExpr.evalF gDefs 64 c0 (.app "toffQft" [.var "mx", .var "gradBits"])
      = (((mxv - 1) * (jg + 1) : ℕ) : ℂ) :=
    toffQft_app_value 63 c0 _ _ mxv (jg + 2) (by rw [evalF_var_any, hmx0])
      (by rw [evalF_var_any, hg0]) hmx (by omega)
  have hQty : SExpr.evalF gDefs 64 c0 (.app "toffQft" [.var "my", .var "gradBits"])
      = (((myv - 1) * (jg + 1) : ℕ) : ℂ) :=
    toffQft_app_value 63 c0 _ _ myv (jg + 2) (by rw [evalF_var_any, hmy0])
      (by rw [evalF_var_any, hg0]) hmy (by omega)
  have hQmx : SExpr.evalF gDefs 64 c0 (.app "measQft" [.var "mx", .var "gradBits"])
      = ((mxv + (mxv - 1) * (jg + 1) : ℕ) : ℂ) :=
    measQft_app_value 63 c0 _ _ mxv (jg + 2) (by rw [evalF_var_any, hmx0])
      (by rw [evalF_var_any, hg0]) hmx (by omega)
  have hQmy : SExpr.evalF gDefs 64 c0 (.app "measQft" [.var "my", .var "gradBits"])
      = ((myv + (myv - 1) * (jg + 1) : ℕ) : ℂ) :=
    measQft_app_value 63 c0 _ _ myv (jg + 2) (by rw [evalF_var_any, hmy0])
      (by rw [evalF_var_any, hg0]) hmy (by omega)
  have hQcx : SExpr.evalF gDefs 64 c0 (.app "cliffQft" [.var "mx", .var "gradBits"])
      = ((mxv + ∑ k ∈ Finset.range (mxv - 1),
            (2 * (min (jg + 2) (mxv - k) - 1) + (14 * (jg + 2) - 15)) : ℕ) : ℂ) :=
    cliffQft_app_value 61 c0 _ _ mxv (jg + 2) (by rw [evalF_var_any, hmx0])
      (by rw [evalF_var_any, hg0]) hmx (by omega)
  have hQcy : SExpr.evalF gDefs 64 c0 (.app "cliffQft" [.var "my", .var "gradBits"])
      = ((myv + ∑ k ∈ Finset.range (myv - 1),
            (2 * (min (jg + 2) (myv - k) - 1) + (14 * (jg + 2) - 15)) : ℕ) : ℂ) :=
    cliffQft_app_value 61 c0 _ _ myv (jg + 2) (by rw [evalF_var_any, hmy0])
      (by rw [evalF_var_any, hg0]) hmy (by omega)
  -- the bare `.var` and `.lit` leaves, named so the `rw` chains below carry no `by` block
  have hMv : SExpr.evalF gDefs 64 c0 (.var "m") = ((mv : ℕ) : ℂ) := by
    rw [evalF_var_any, hmv0]
  have hFv : SExpr.evalF gDefs 64 c0 (.var "f") = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [evalF_var_any, hf0]
  have hGv : SExpr.evalF gDefs 64 c0 (.var "gradBits") = (((jg + 2 : ℕ)) : ℂ) := by
    rw [evalF_var_any, hg0]
  have hL1 : SExpr.evalF gDefs 64 c0 (.lit 1) = ((1 : ℕ) : ℂ) := evalF_lit_any _ _ _ _
  have hMin : SExpr.evalF gDefs 64 c0 (.min (.var "gradBits") (.lit 2))
      = ((min (jg + 2) 2 : ℕ) : ℂ) :=
    evalF_min_nat gDefs 64 c0 _ _ (jg + 2) 2 hGv (evalF_lit_any _ _ _ _)
  have htoff : SExpr.evalF gDefs 64 c0
      (.add (.add (.app "toffApprox" [.var "P"]) (.app "toffQft" [.var "mx", .var "gradBits"]))
            (.app "toffQft" [.var "my", .var "gradBits"]))
      = (((topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).toff : ℕ) : ℂ) := by
    rw [evalF_add_nat gDefs 64 c0 _ _ _ _ (evalF_add_nat gDefs 64 c0 _ _ _ _ hAt hQtx) hQty]
    refine congrArg _ ?_
    rw [topCost_toff]
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · -- t : `7·(…) + (if 3 ≤ gradBits then 1 else 0)`
    have hite := evalF_gradBits_ite c0 (jg + 2) hg0
    refine toI_of_natCast_eq ?_
    rw [evalF_add_nat gDefs 64 c0 _ _ _ _
        (evalF_mul_nat gDefs 64 c0 _ _ 7 _ (evalF_lit_any _ _ _ _) htoff) hite]
    exact congrArg _ (topCost_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · -- rot : `max(0, gradBits − 3)`
    refine toI_of_natCast_eq ?_
    rw [topCost_rot]
    · rw [evalF_max_any, evalF_lit_any, evalF_sub_any, evalF_var_any, evalF_lit_any, hg0]
      by_cases h : 3 ≤ jg + 2
      · have hre : ((0 : ℕ) : ℂ).re ≤ ((((jg + 2 : ℕ)) : ℂ) - ((3 : ℕ) : ℂ)).re := by
          simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_zero, Complex.zero_re]
          have h3 : ((3 : ℕ) : ℝ) ≤ (((jg + 2 : ℕ)) : ℝ) := by exact_mod_cast h
          push_cast at h3 ⊢
          linarith
        rw [if_pos hre, show (((jg + 2 : ℕ)) : ℂ) = (((jg + 2 - 3 : ℕ) : ℕ) : ℂ) + ((3 : ℕ) : ℂ)
              by rw [← Nat.cast_add]; congr 1; omega]
        ring
      · have hre : ¬ ((0 : ℕ) : ℂ).re ≤ ((((jg + 2 : ℕ)) : ℂ) - ((3 : ℕ) : ℂ)).re := by
          simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_zero, Complex.zero_re, not_le]
          have h3 : (((jg + 2 : ℕ)) : ℝ) < ((3 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : jg + 2 < 3)
          push_cast at h3 ⊢
          linarith
        rw [if_neg hre, show (jg + 2 - 3 : ℕ) = 0 from by omega]
  · -- meas
    refine toI_of_natCast_eq ?_
    have m1 := evalF_add_nat gDefs 64 c0 _ _ _ _ hAm hFv
    have m2 := evalF_add_nat gDefs 64 c0 _ _ _ _ m1 hL1
    have m3 := evalF_add_nat gDefs 64 c0 _ _ _ _ m2 hQmx
    have m4 := evalF_add_nat gDefs 64 c0 _ _ _ _ m3 hQmy
    rw [m4]
    refine congrArg _ ?_
    rw [topCost_meas (hmx := hmx) (hmy := hmy)]
  · -- clifford
    refine toI_of_natCast_eq ?_
    have k1 := evalF_add_nat gDefs 64 c0 _ _ _ _ hMv hAc
    have k2 := evalF_add_nat gDefs 64 c0 _ _ _ _ k1 hFv
    have k3 := evalF_add_nat gDefs 64 c0 _ _ _ _ k2 hL1
    have k4 := evalF_add_nat gDefs 64 c0 _ _ _ _ k3 hGv
    have k5 := evalF_add_nat gDefs 64 c0 _ _ _ _ k4 hMin
    have k6 := evalF_add_nat gDefs 64 c0 _ _ _ _ k5 hQcx
    have k7 := evalF_add_nat gDefs 64 c0 _ _ _ _ k6 hQcy
    rw [k7]
    refine congrArg _ ?_
    rw [topCost_cliff (hmx := hmx) (hmy := hmy)]

/-! ### §33e ★★★★★★ **`gidney2025` — THE TWENTY-FIFTH COLUMN, WELDED** -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE WHOLE-PROGRAM COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED PROGRAM, at ABSTRACT widths, against a REAL `Tanf` AND a REAL `Tbar`.

★ FAITHFULNESS, SAID ONCE MORE AT THE TOP: Gidney 2025 publishes **Toffolis and qubits**
(`tbl:logical-costs`) and `Additions|Lookups|Phaseups|Toffolis` (`tbl:subroutine-tallies`).  There
is NO Clifford, T or measurement column in the paper, so those three keys say "the circuit agrees
with our own `resource` line", never "the circuit agrees with Gidney".  ⚠ And `specCostOK`
constrains five keys of the nine — `spec gidney2025` happens to write exactly those five, so for
this one block "five of nine" costs nothing. -/
theorem gidney2025_R_count_parsed_holds
    (dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
     psv o1v o3av o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat)
    (env lenv : VarEnv) (off : Nat) (aenv : ArrEnv)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hmv : (GExpr.var "m").eval env aenv = mv)
    (hmb : (GExpr.var "maskBits").eval env aenv = mbv)
    (hP : (GExpr.var "P").eval env aenv = Pv)
    (hW1 : (GExpr.var "W1").eval env aenv = W1v)
    (hw1 : (GExpr.var "w1").eval env aenv = w1v)
    (hDv : (GExpr.var "D").eval env aenv = Dv)
    (hcl : (GExpr.var "cl").eval env aenv = clv)
    (hw3 : (GExpr.var "w3").eval env aenv = w3v)
    (hWA : (GExpr.var "W3a").eval env aenv = W3av)
    (hWB : (GExpr.var "W3b").eval env aenv = W3bv)
    (hell : (GExpr.var "ell").eval env aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval env aenv = w4v)
    (hW4 : (GExpr.var "W4").eval env aenv = W4v)
    (hfv : (GExpr.var "f").eval env aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval env aenv = trv)
    (hps : (GExpr.var "primeStride").eval env aenv = psv)
    (ho1 : (GExpr.var "offL1").eval env aenv = o1v)
    (ho3b : (GExpr.var "offL3b").eval env aenv = o3bv)
    (ho3c : (GExpr.var "offL3c").eval env aenv = o3cv)
    (ho4 : (GExpr.var "offL4").eval env aenv = o4v)
    (hmxE : (GExpr.var "mx").eval env aenv = mxv)
    (hmyE : (GExpr.var "my").eval env aenv = myv)
    (hgb : (GExpr.var "gradBits").eval env aenv = jg + 2)
    (hPm1 : ∀ k, k < Pv → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pAtN k - 1)
    (hPmod : ∀ k, k < Pv → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pAtN k)
    (hw12 : 2 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v)
    (hm2 : W1v * w1v < mv + w1v) (hclD : clv ≤ Dv) (hclbig : 65171 ≤ 2 ^ clv)
    (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) (hmx : 1 ≤ mxv) (hmy : 1 ≤ myv) :
    SpecCost env aenv (elabAt gGadgets aenv (off + 60) env gProgC) gTopReq gDefs 64
      (gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar) :=
  Meaning.SpecCost.intro
    (gidney2025_elab_cost env env off mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3bv o3cv o4v mxv myv jg tanf tbar hanf hbar hmv hmb hP hW1 hw1 hDv hcl hw3 hWA
      hWB hell hw4 hW4 hfv htr hps ho1 ho3b ho3c ho4 hmxE hmyE hgb hPm1 hPmod
      hw12 hD2 hcl2 hw3p hw4p)
    (gidney2025_R_count_parsed dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar hD2 hm2 hcl2 hclD hclbig hWa hWb hmx hmy)

/-! ### §33f ⚠⚠ THE CONTROLS, AND THE ONE PRECONDITION THE ARTIFACT DOES NOT STATE -/

/-- ★ THE WITNESS ENVIRONMENT.  Every value here is a row of
    `python scripts/ProbeG25OnePrimeAdmissible.py --top`. -/
def gTopEnv : VarEnv :=
  [ ("m", 4), ("maskBits", 1), ("P", 2)
  , ("W1", 2), ("w1", 2), ("D", 21), ("cl", 17)
  , ("w3", 2), ("W3a", 9), ("W3b", 8), ("ell", 16), ("w4", 2), ("W4", 9), ("f", 24)
  , ("trunc", 14000000), ("primeStride", 8192)
  , ("offL1", 0), ("offL3a", 1024), ("offL3b", 2048), ("offL3c", 3072), ("offL4", 4096)
  , ("mx", 3), ("my", 1), ("gradBits", 4)
  , ("gradBase", 0), ("expBase", 12), ("dlogBase", 16), ("accBase", 85), ("resBase", 163)
  , ("helpBase", 217), ("addrBase", 271), ("ppBase", 279), ("top", 295)
  , ("recBase", 34949), ("recTop", 35007), ("ehLogD", 3) ]

def gTopArr : ArrEnv :=
  [ ("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)
  , ("Pmod", pAtN), ("Pm1", fun k => pAtN k - 1) ]

/-- ⚠⚠⚠ **ANTI-VACUITY AT A POINT WHERE 44 OF `spec gidney2025`'s 44 OWN CONJUNCTS HOLD — AND THE
    POINT IS A DERIVATION, NOT A SEARCH.**

`python scripts/ProbeG25OnePrimeAdmissible.py --top` prints all 47 rows and reports **47 of 47
TRUE — 44 from the block's OWN `requires`, 3 from its CALLEE's and ABSENT from its own**, at

    P = 2  maskBits = 1  D = 21  cl = 17  ell = 16  w3 = 2  W3a = 9  W3b = 8
    w1 = 2  W1 = 2  m = 4  w4 = 2  W4 = 9  f = 24  trunc = 14000000
    mx = 3  my = 1  gradBits = 4  ehLogD = 3
    gradBase 0  expBase 12  dlogBase 16  accBase 85  resBase 163  helpBase 217
    addrBase 271  ppBase 279  top 295  cb 34939  recBase 34949  recTop 35007  dim 35007

⚠⚠ **`--only gidney2025` IS `12000 tried / 12000 DISCARDED`, AND NO `--points` WOULD HAVE HELPED**
— the conjuncts fight each other and the point has to be DERIVED:
`pAt(i)−1 < 2^cl` forces `cl ≥ 17`; `2 ≤ mx − my` with `1 ≤ my` forces `m ≥ 4`; `m < 2^(D−cl)` then
forces `D − cl ≥ 3`; `cl ≤ W3a·w3` at `w3 = 2` forces `W3a ≥ 9`; `ell + 1 ≤ W4·w4` forces `W4 ≥ 9`;
and `P·W4·(Mtrunc(765770679491,20) − 1) < trunc ≤ 2^f` with `Mtrunc = 730295` forces `f ≥ 24`.
Each of those six is a printed ROW of the checker, not a sentence in this docstring.

★ **`spec gidney2025` HAS NO BINDER PREFIX** — the block opens straight into `requires`.  Checked,
not assumed: a peer lost a column to a witness that met every conjunct under the WRONG prefix.

⚠ `P = 2`, `gradBits = 4` AND `mx ≠ my` ARE LOAD-BEARING.  `P = 1` satisfies every conjunct and
would let a ledger that collapsed the prime-indexed `Σ` pass.  `gradBits = 3` would make
`max(0, gradBits − 3) = 0` and the `rot` column would be tested by nothing; at `4` it is `1`.
`mx = my` would make the two `gQftMeasure` columns identical and a swapped pair invisible. -/
theorem gidney2025_column_is_satisfiable :
    SpecCost gTopEnv gTopArr (elabAt gGadgets gTopArr (0 + 60) gTopEnv gProgC) gTopReq gDefs 64
      (gCtxTop 35007 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000 8192 0 1024 2048 3072 4096 3 1 2
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gidney2025_R_count_parsed_holds 35007 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000
    8192 0 1024 2048 3072 4096 3 1 2
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) gTopEnv gTopEnv 0 gTopArr
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun k _ => rfl) (fun k _ => rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- ⚠ `gidney2025` IS A `program` BLOCK, SO THERE IS NO `.call` TO REFUSE — the `∃` in `SpecCost`
    is still load-bearing, but what it excludes here is an UNDER-FUELLED elaborate: at fuel `0`
    the program is still a `.call`-carrying `Circ` and `Circ.cost?` is `none`. -/
theorem gidney2025_unelaborated_program_refuses_to_price :
    Circ.cost? gTopEnv gTopArr gProgC = none := by
  rw [gidney2025_program_is_the_parse]; rfl

#print axioms gidney2025_is_not_a_gadget
#print axioms gProgC_has_calls
#print axioms gidney2025_program_is_the_parse
#print axioms toffQft_app_value
#print axioms measQft_app_value
#print axioms cliffQft_app_value
#print axioms toffApprox_app_value
#print axioms measApprox_app_value
#print axioms cliffApprox_app_value
#print axioms cost_H_band
#print axioms gidney2025_elab_cost
#print axioms gidney2025_resource_is_the_parse
#print axioms evalF_gradBits_ite
#print axioms topCost_toff
#print axioms topCost_t
#print axioms topCost_rot
#print axioms topCost_meas
#print axioms topCost_cliff
#print axioms gidney2025_R_count_parsed
#print axioms gidney2025_R_count_parsed_holds
#print axioms gidney2025_column_is_satisfiable
#print axioms gidney2025_unelaborated_program_refuses_to_price

end FormalRV.Audit.Gidney2025.ResourceProof
