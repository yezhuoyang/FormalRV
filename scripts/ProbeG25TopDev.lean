/-
  scripts/ProbeG25TopDev.lean — SCRATCH DEV MODULE for §33 (`gidney2025`, the WHOLE-PROGRAM column).
  ⚠ NOT A DELIVERABLE.  Moves into `FormalRV/Audit/Gidney2025/ResourceProof.lean` once it builds.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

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

/-- ⚠ DEV-ONLY SHIM — `private` in `ResourceProof.lean`.  DELETED ON MERGE. -/
theorem evalF_sum_fin' (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr)
    (n : Nat) (g : Nat → Nat) (hn : toN (SExpr.evalF gDefs f c bd) = n)
    (hpt : ∀ j, j < n → SExpr.evalF gDefs f (c.withVar v ((j : ℕ) : ℂ)) bo = ((g j : ℕ) : ℂ)) :
    SExpr.evalF gDefs f c (.sum v bd bo) = ((∑ j ∈ Finset.range n, g j : ℕ) : ℂ) := by
  rw [evalF_sum_nat gDefs f c v bd bo n g hn hpt, Meaning.sum_map_range_eq_finset_sum]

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
  refine evalF_sum_fin' (F + 2) c1 "k" _ _ (wv - 1)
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
  refine evalF_sum_fin' (F + 5) c1 "i" _ _ Pv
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
  refine evalF_sum_fin' (F + 5) c1 "i" _ _ Pv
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
  refine evalF_sum_fin' (F + 7) c1 "i" _ _ Pv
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
    (fun _ => ({ cliff := 1 } : Cost)) mv (by simpa [GExpr.eval] using hmv)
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
  exact FormalRV.QParamSpec.Grover.cost_seq
    (cost_H_band lenv env (f + 57) mv hmv)
    (FormalRV.QParamSpec.Grover.cost_seq
      (gApproxModexp_elab_cost env lenv f _ MapExpr.idM rfl
        mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v
        tanf tbar hanf hbar hmb hP hW1 hw1 hmv hDv hcl hw3 hWA hWB hell hw4 hW4 hfv htr hps
        ho1 ho3b ho3c ho4 hPm1 hPmod hw12 hD2 hcl2 hw3p hw4p)
      (FormalRV.QParamSpec.Grover.cost_seq
        (mzDescending_elab_cost env lenv (f + 51) _ _ _ _ MapExpr.idM rfl (eFv + 2)
          (by show (GExpr.var "f").eval env aenv + 1 = eFv + 2; rw [hfv]))
        (FormalRV.QParamSpec.Grover.cost_seq
          (gGradientPrep_elab_cost env lenv (f + 52) _ _ MapExpr.idM rfl (jg + 2) hgb)
          (FormalRV.QParamSpec.Grover.cost_seq
            (gQftMeasure_elab_cost env lenv (f + 31) _ _ _ _ _ MapExpr.idM rfl mxv jg hmx hgb)
            (gQftMeasure_elab_cost env lenv (f + 31) _ _ _ _ _ MapExpr.idM rfl myv jg
              hmy hgb)))))

end FormalRV.Audit.Gidney2025.ResourceProof
