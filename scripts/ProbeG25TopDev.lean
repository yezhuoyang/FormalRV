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

end FormalRV.Audit.Gidney2025.ResourceProof
