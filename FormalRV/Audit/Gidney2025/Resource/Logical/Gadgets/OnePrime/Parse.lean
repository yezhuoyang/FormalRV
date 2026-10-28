import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail
import FormalRV.Audit.Gidney2025.Semantic.Bindings.Elaboration

/-!
# Gidney2025 resource proof: `gOnePrime`, its parsed body

`gOnePrime`'s body off the `repr` dump, with its two parameters `i` and `cb` abstracted
(`onePrimeBody`).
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

/-! ### §31a The parse — `gOnePrime`'s body, off the `repr` dump, with its two parameters
abstracted. -/

def onePrimeBody (i cb : GExpr) : Circ :=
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
       GExpr.add
         (GExpr.mul
           (i)
           (GExpr.var "primeStride"))
         (GExpr.var "offL1"),
       cb]
      (MapExpr.idM))
    (Circ.seq
      (Circ.call
        "gLoop2"
        [GExpr.var "D",
         GExpr.var "cl",
         GExpr.idx "Pm1" (i),
         GExpr.var "dlogBase",
         GExpr.add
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
               (GExpr.lit 2)))]
        (MapExpr.idM))
      (Circ.seq
        (Circ.call
          "gLoop3"
          [GExpr.var "w3",
           GExpr.var "W3a",
           GExpr.var "W3b",
           GExpr.var "ell",
           GExpr.idx "Pmod" (i),
           GExpr.var "dlogBase",
           GExpr.var "resBase",
           GExpr.var "addrBase",
           GExpr.var "ppBase",
           GExpr.var "helpBase",
           GExpr.add
             (GExpr.mul
               (i)
               (GExpr.var "primeStride"))
             (GExpr.var "offL3c"),
           GExpr.add (GExpr.var "recBase")
             (GExpr.mul i (GExpr.add
               (GExpr.mul (GExpr.sub (GExpr.var "W3a") (GExpr.lit 2)) (GExpr.var "W3b"))
               (GExpr.lit 2))),
           GExpr.add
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
             (GExpr.mul
               (GExpr.sub
                 (GExpr.var "D")
                 (GExpr.var "cl"))
               (GExpr.sub
                 (GExpr.add
                   (GExpr.var "D")
                   (GExpr.var "cl"))
                 (GExpr.lit 2)))]
          (MapExpr.idM))
        (Circ.seq
          (Circ.call
            "gLoop4"
            [GExpr.var "w4",
             GExpr.var "W4",
             GExpr.var "f",
             GExpr.var "trunc",
             GExpr.var "resBase",
             GExpr.var "accBase",
             GExpr.var "addrBase",
             GExpr.var "ppBase",
             GExpr.add
               (GExpr.mul
                 (i)
                 (GExpr.var "primeStride"))
               (GExpr.var "offL4"),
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
                 (GExpr.lit 1))]
            (MapExpr.idM))
          (Circ.seq
            (Circ.call
              "gUnloop3"
              [GExpr.var "w3",
               GExpr.var "W3a",
               GExpr.var "W3b",
               GExpr.var "ell",
               GExpr.idx "Pmod" (i),
               GExpr.var "dlogBase",
               GExpr.var "resBase",
               GExpr.var "addrBase",
               GExpr.var "ppBase",
               GExpr.var "helpBase",
               GExpr.add
                 (GExpr.mul
                   (i)
                   (GExpr.var "primeStride"))
                 (GExpr.var "offL3b"),
               GExpr.add
                 (GExpr.mul
                   (i)
                   (GExpr.var "primeStride"))
                 (GExpr.var "offL3c"),
               GExpr.add
                 (GExpr.mul
                   (i)
                   (GExpr.var "primeStride"))
                 (GExpr.var "offL3a"),
               GExpr.add (GExpr.var "recBase")
                 (GExpr.mul i (GExpr.add
                   (GExpr.mul (GExpr.sub (GExpr.var "W3a") (GExpr.lit 2)) (GExpr.var "W3b"))
                   (GExpr.lit 2))),
               GExpr.add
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
                     (GExpr.var "w4")))]
              (MapExpr.idM))
            (Circ.call
              "gUnloop2"
              [GExpr.var "D",
               GExpr.var "cl",
               GExpr.idx "Pm1" (i),
               GExpr.var "dlogBase",
               GExpr.add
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
                       (GExpr.lit 1))))]
              (MapExpr.idM))))))


theorem gOnePrime_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gOnePrime" = some d
      ∧ d.params = ["i", "cb"] ∧ d.body = onePrimeBody (.var "i") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

theorem onePrimeBody_substE (x y : GExpr) :
    (onePrimeBody (.var "i") (.var "cb")).substE [("i", x), ("cb", y)] = onePrimeBody x y := rfl

end FormalRV.Audit.Gidney2025.ResourceProof
