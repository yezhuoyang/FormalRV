import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneWinLower

/-!
# The lanes' rests, lowered

`gRestL(t, cb)` runs, lane by lane, the five later calls of Gidney2025's one-prime unit on lane
`k`'s registers for prime `k*Lp + t`. Its parsed call lowers to the lanes' rest commands
(`rest_call_lower`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some)
open CxGenvCongr (callNames)
open OnePrimeFramed (cb2 cb3 cb4 cb5 cb6 l2W u3W w3v w4v w5v pW rs rb)
open HoareDlogTables (Tables)
open HoareLoop1LookupContract (recordStride)

/-- `gRestLane`'s parsed body, verbatim: lane `k`'s five later calls at trip `t`, its records at
`cb` -/
def laneBodyP : Circ :=
  Circ.seq
    (Circ.call
      "gLoop2"
      [GExpr.var "D",
       GExpr.var "cl",
       GExpr.idx
         "Pm1"
         (GExpr.add
           (GExpr.mul
             (GExpr.var "k")
             (GExpr.div (GExpr.var "P") (GExpr.var "K")))
           (GExpr.var "t")),
       GExpr.add
         (GExpr.var "dlogBase")
         (GExpr.mul
           (GExpr.sub
             (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
             (GExpr.var "k"))
           (GExpr.var "dlogStride")),
       GExpr.var "cb"]
      (MapExpr.gen (GExpr.var "#i")))
    (Circ.seq
      (Circ.call
        "gLoop3"
        [GExpr.var "w3",
         GExpr.var "W3a",
         GExpr.var "W3b",
         GExpr.var "ell",
         GExpr.idx
           "Pmod"
           (GExpr.add
             (GExpr.mul
               (GExpr.var "k")
               (GExpr.div (GExpr.var "P") (GExpr.var "K")))
             (GExpr.var "t")),
         GExpr.add
           (GExpr.var "dlogBase")
           (GExpr.mul
             (GExpr.sub
               (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
               (GExpr.var "k"))
             (GExpr.var "dlogStride")),
         GExpr.add
           (GExpr.var "resBase")
           (GExpr.mul
             (GExpr.sub
               (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
               (GExpr.var "k"))
             (GExpr.var "restStride")),
         GExpr.add
           (GExpr.var "addrBase")
           (GExpr.mul
             (GExpr.sub
               (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
               (GExpr.var "k"))
             (GExpr.var "restStride")),
         GExpr.add
           (GExpr.var "ppBase")
           (GExpr.mul
             (GExpr.sub
               (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
               (GExpr.var "k"))
             (GExpr.var "restStride")),
         GExpr.add
           (GExpr.var "helpBase")
           (GExpr.mul
             (GExpr.sub
               (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
               (GExpr.var "k"))
             (GExpr.var "restStride")),
         GExpr.add
           (GExpr.mul
             (GExpr.add
               (GExpr.mul
                 (GExpr.var "k")
                 (GExpr.div (GExpr.var "P") (GExpr.var "K")))
               (GExpr.var "t"))
             (GExpr.var "primeStride"))
           (GExpr.var "offL3c"),
         GExpr.add
           (GExpr.add
             (GExpr.add
               (GExpr.var "recBase")
               (GExpr.mul
                 (GExpr.mul (GExpr.var "K") (GExpr.var "W1"))
                 (GExpr.sub
                   (GExpr.add
                     (GExpr.sub
                       (GExpr.pow (GExpr.lit 2) (GExpr.var "w1"))
                       (GExpr.var "w1"))
                     (GExpr.mul (GExpr.lit 2) (GExpr.var "D")))
                   (GExpr.lit 2))))
             (GExpr.mul
               (GExpr.add
                 (GExpr.var "P")
                 (GExpr.mul
                   (GExpr.div (GExpr.var "P") (GExpr.var "K"))
                   (GExpr.sub (GExpr.var "K") (GExpr.lit 1))))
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
                   (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
                   (GExpr.sub
                     (GExpr.add (GExpr.var "D") (GExpr.var "cl"))
                     (GExpr.lit 2))))))
           (GExpr.mul
             (GExpr.add
               (GExpr.mul
                 (GExpr.var "k")
                 (GExpr.div (GExpr.var "P") (GExpr.var "K")))
               (GExpr.var "t"))
             (GExpr.add
               (GExpr.mul
                 (GExpr.sub (GExpr.var "W3a") (GExpr.lit 2))
                 (GExpr.var "W3b"))
               (GExpr.lit 2))),
         GExpr.add
           (GExpr.var "cb")
           (GExpr.mul
             (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
             (GExpr.sub
               (GExpr.add (GExpr.var "D") (GExpr.var "cl"))
               (GExpr.lit 2)))]
        (MapExpr.gen (GExpr.var "#i")))
      (Circ.seq
        (Circ.call
          "gLoop4"
          [GExpr.var "w4",
           GExpr.var "W4",
           GExpr.var "f",
           GExpr.var "trunc",
           GExpr.add
             (GExpr.var "resBase")
             (GExpr.mul
               (GExpr.sub
                 (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
                 (GExpr.var "k"))
               (GExpr.var "restStride")),
           GExpr.var "accBase",
           GExpr.add
             (GExpr.var "addrBase")
             (GExpr.mul
               (GExpr.sub
                 (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
                 (GExpr.var "k"))
               (GExpr.var "restStride")),
           GExpr.add
             (GExpr.var "ppBase")
             (GExpr.mul
               (GExpr.sub
                 (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
                 (GExpr.var "k"))
               (GExpr.var "restStride")),
           GExpr.add
             (GExpr.mul
               (GExpr.add
                 (GExpr.mul
                   (GExpr.var "k")
                   (GExpr.div (GExpr.var "P") (GExpr.var "K")))
                 (GExpr.var "t"))
               (GExpr.var "primeStride"))
             (GExpr.var "offL4"),
           GExpr.add
             (GExpr.add
               (GExpr.var "cb")
               (GExpr.mul
                 (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
                 (GExpr.sub
                   (GExpr.add (GExpr.var "D") (GExpr.var "cl"))
                   (GExpr.lit 2))))
             (GExpr.add
               (GExpr.add
                 (GExpr.add
                   (GExpr.sub
                     (GExpr.sub
                       (GExpr.pow
                         (GExpr.lit 2)
                         (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
                       (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
                     (GExpr.lit 1))
                   (GExpr.mul
                     (GExpr.sub (GExpr.var "W3a") (GExpr.lit 2))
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
          (MapExpr.gen (GExpr.var "#i")))
        (Circ.seq
          (Circ.call
            "gUnloop3"
            [GExpr.var "w3",
             GExpr.var "W3a",
             GExpr.var "W3b",
             GExpr.var "ell",
             GExpr.idx
               "Pmod"
               (GExpr.add
                 (GExpr.mul
                   (GExpr.var "k")
                   (GExpr.div (GExpr.var "P") (GExpr.var "K")))
                 (GExpr.var "t")),
             GExpr.add
               (GExpr.var "dlogBase")
               (GExpr.mul
                 (GExpr.sub
                   (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
                   (GExpr.var "k"))
                 (GExpr.var "dlogStride")),
             GExpr.add
               (GExpr.var "resBase")
               (GExpr.mul
                 (GExpr.sub
                   (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
                   (GExpr.var "k"))
                 (GExpr.var "restStride")),
             GExpr.add
               (GExpr.var "addrBase")
               (GExpr.mul
                 (GExpr.sub
                   (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
                   (GExpr.var "k"))
                 (GExpr.var "restStride")),
             GExpr.add
               (GExpr.var "ppBase")
               (GExpr.mul
                 (GExpr.sub
                   (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
                   (GExpr.var "k"))
                 (GExpr.var "restStride")),
             GExpr.add
               (GExpr.var "helpBase")
               (GExpr.mul
                 (GExpr.sub
                   (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
                   (GExpr.var "k"))
                 (GExpr.var "restStride")),
             GExpr.add
               (GExpr.mul
                 (GExpr.add
                   (GExpr.mul
                     (GExpr.var "k")
                     (GExpr.div (GExpr.var "P") (GExpr.var "K")))
                   (GExpr.var "t"))
                 (GExpr.var "primeStride"))
               (GExpr.var "offL3b"),
             GExpr.add
               (GExpr.mul
                 (GExpr.add
                   (GExpr.mul
                     (GExpr.var "k")
                     (GExpr.div (GExpr.var "P") (GExpr.var "K")))
                   (GExpr.var "t"))
                 (GExpr.var "primeStride"))
               (GExpr.var "offL3c"),
             GExpr.add
               (GExpr.mul
                 (GExpr.add
                   (GExpr.mul
                     (GExpr.var "k")
                     (GExpr.div (GExpr.var "P") (GExpr.var "K")))
                   (GExpr.var "t"))
                 (GExpr.var "primeStride"))
               (GExpr.var "offL3a"),
             GExpr.add
               (GExpr.add
                 (GExpr.add
                   (GExpr.var "recBase")
                   (GExpr.mul
                     (GExpr.mul (GExpr.var "K") (GExpr.var "W1"))
                     (GExpr.sub
                       (GExpr.add
                         (GExpr.sub
                           (GExpr.pow
                             (GExpr.lit 2)
                             (GExpr.var "w1"))
                           (GExpr.var "w1"))
                         (GExpr.mul (GExpr.lit 2) (GExpr.var "D")))
                       (GExpr.lit 2))))
                 (GExpr.mul
                   (GExpr.add
                     (GExpr.var "P")
                     (GExpr.mul
                       (GExpr.div (GExpr.var "P") (GExpr.var "K"))
                       (GExpr.sub (GExpr.var "K") (GExpr.lit 1))))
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
                       (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
                       (GExpr.sub
                         (GExpr.add
                           (GExpr.var "D")
                           (GExpr.var "cl"))
                         (GExpr.lit 2))))))
               (GExpr.mul
                 (GExpr.add
                   (GExpr.mul
                     (GExpr.var "k")
                     (GExpr.div (GExpr.var "P") (GExpr.var "K")))
                   (GExpr.var "t"))
                 (GExpr.add
                   (GExpr.mul
                     (GExpr.sub (GExpr.var "W3a") (GExpr.lit 2))
                     (GExpr.var "W3b"))
                   (GExpr.lit 2))),
             GExpr.add
               (GExpr.add
                 (GExpr.add
                   (GExpr.var "cb")
                   (GExpr.mul
                     (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
                     (GExpr.sub
                       (GExpr.add (GExpr.var "D") (GExpr.var "cl"))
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
                         (GExpr.sub (GExpr.var "W3a") (GExpr.lit 2))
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
                         (GExpr.mul (GExpr.lit 5) (GExpr.var "f")))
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
            (MapExpr.gen (GExpr.var "#i")))
          (Circ.call
            "gUnloop2"
            [GExpr.var "D",
             GExpr.var "cl",
             GExpr.idx
               "Pm1"
               (GExpr.add
                 (GExpr.mul
                   (GExpr.var "k")
                   (GExpr.div (GExpr.var "P") (GExpr.var "K")))
                 (GExpr.var "t")),
             GExpr.add
               (GExpr.var "dlogBase")
               (GExpr.mul
                 (GExpr.sub
                   (GExpr.sub (GExpr.var "K") (GExpr.lit 1))
                   (GExpr.var "k"))
                 (GExpr.var "dlogStride")),
             GExpr.add
               (GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.var "cb")
                     (GExpr.mul
                       (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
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
                       (GExpr.sub (GExpr.var "W3a") (GExpr.lit 2))
                       (GExpr.mul
                         (GExpr.mul (GExpr.lit 2) (GExpr.var "W3b"))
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
                     (GExpr.mul (GExpr.lit 2) (GExpr.var "ell")))
                   (GExpr.lit 2))
                 (GExpr.mul
                   (GExpr.lit 2)
                   (GExpr.sub
                     (GExpr.sub
                       (GExpr.pow (GExpr.lit 2) (GExpr.var "w3"))
                       (GExpr.var "w3"))
                     (GExpr.lit 1))))]
            (MapExpr.gen (GExpr.var "#i"))))))

/-- `gRestL`'s parsed body, verbatim: `gRestLane` on every lane -/
def restBodyP : Circ :=
  Circ.forRange
    "k"
    (GExpr.lit 0)
    (GExpr.var "K")
    (Circ.call
      "gRestLane"
      [GExpr.var "k",
       GExpr.var "t",
       GExpr.add
         (GExpr.var "cb")
         (GExpr.mul
           (GExpr.var "k")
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
                       (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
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
                       (GExpr.sub (GExpr.var "W3a") (GExpr.lit 2))
                       (GExpr.mul
                         (GExpr.mul (GExpr.lit 2) (GExpr.var "W3b"))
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
                     (GExpr.mul (GExpr.lit 2) (GExpr.var "ell")))
                   (GExpr.lit 2))
                 (GExpr.mul
                   (GExpr.lit 2)
                   (GExpr.sub
                     (GExpr.sub
                       (GExpr.pow (GExpr.lit 2) (GExpr.var "w3"))
                       (GExpr.var "w3"))
                     (GExpr.lit 1)))))
             (GExpr.mul
               (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
               (GExpr.sub
                 (GExpr.add (GExpr.var "D") (GExpr.var "cl"))
                 (GExpr.lit 2)))))]
      (MapExpr.gen (GExpr.var "#i")))

/-- `gRestL`'s parsed definition -/
def restDef : GadgetDef := (GadgetEnv.find lGadgets "gRestL").getD ⟨"", [], .skip, ""⟩

theorem rest_find : GadgetEnv.find lGadgets "gRestL" = some restDef := rfl
theorem rest_params : restDef.params = ["t", "cb"] := rfl
theorem rest_body : restDef.body = restBodyP := rfl

/-- `gRestLane`'s parsed definition -/
def laneDef : GadgetDef := (GadgetEnv.find lGadgets "gRestLane").getD ⟨"", [], .skip, ""⟩

theorem lane_find : GadgetEnv.find lGadgets "gRestLane" = some laneDef := rfl
theorem lane_params : laneDef.params = ["k", "t", "cb"] := rfl
theorem lane_body : laneDef.body = laneBodyP := rfl

/-- the five calls' arguments -/
def a2 : List GExpr := match laneBodyP with | .seq (.call _ a _) _ => a | _ => []
def a3 : List GExpr := match laneBodyP with
  | .seq _ (.seq (.call _ a _) _) => a | _ => []
def a4 : List GExpr := match laneBodyP with
  | .seq _ (.seq _ (.seq (.call _ a _) _)) => a | _ => []
def a5 : List GExpr := match laneBodyP with
  | .seq _ (.seq _ (.seq _ (.seq (.call _ a _) _))) => a | _ => []
def a6 : List GExpr := match laneBodyP with
  | .seq _ (.seq _ (.seq _ (.seq _ (.call _ a _)))) => a | _ => []

theorem laneBodyP_shape : laneBodyP =
    .seq (.call "gLoop2" a2 .idM) (.seq (.call "gLoop3" a3 .idM) (.seq (.call "gLoop4" a4 .idM)
      (.seq (.call "gUnloop3" a5 .idM) (.call "gUnloop2" a6 .idM)))) := rfl

/-- the lane record base `gRestL` passes lane `k` -/
def laneCb : GExpr := match restBodyP with | .forRange _ _ _ (.call _ [_, _, e] _) => e | _ => .lit 0

theorem restBodyP_shape : restBodyP = .forRange "k" (.lit 0) (.var "K")
    (.call "gRestLane" [.var "k", .var "t", laneCb] .idM) := rfl

/-- the substitution of `gRestL`'s arguments -/
def restσ (t cb : Nat) : List (String × GExpr) := [("t", .lit t), ("cb", .lit cb)]

theorem eval_restσ (t cb : Nat) (env : VarEnv) (aenv : ArrEnv) (e : GExpr) :
    (e.subst (restσ t cb)).eval env aenv = e.eval (("t", t) :: ("cb", cb) :: env) aenv := by
  rw [FormalRV.Contract.CircIR.eval_subst]; rfl

/-- the substitution of `gRestLane`'s arguments -/
def laneσ (k t cb : Nat) : List (String × GExpr) := [("k", .lit k), ("t", .lit t), ("cb", .lit cb)]

theorem eval_laneσ (k t cb : Nat) (env : VarEnv) (aenv : ArrEnv) (e : GExpr) :
    (e.subst (laneσ k t cb)).eval env aenv =
      e.eval (("k", k) :: ("t", t) :: ("cb", cb) :: env) aenv := by
  rw [FormalRV.Contract.CircIR.eval_subst]; rfl

/-- the unit's five later calls, right-nested as the parsed sequence lowers them -/
noncomputable def restBodyR (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  .useq (HoareLoop2Coherent.command (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1) (v "dlogBase")
      (cb2 v))
    (.useq (HoareLoop3A2ParentContract.command (w3v TB v) aenv)
    (.useq (HoareLoop4LoopLowering.command (w4v v) aenv tb)
    (.useq (HoareUnloop3TopLowering.command (w5v TB v) aenv tb)
      (HoareUnloop2Coherent.command (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1) (v "dlogBase")
        (cb6 v)))))

theorem restBodyR_eval (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (ρ : DensityMat (v "dim")) :
    c_eval (restBodyR TB v aenv tb) ρ = c_eval (OnePrimeFramed.restBody TB v aenv tb) ρ := by
  unfold restBodyR OnePrimeFramed.restBody
  rfl

/-- `gRestLane`'s body at literal arguments -/
def restCellσ (k t cb : Nat) : Circ :=
  .seq (.call "gLoop2" (a2.map (fun e ↦ e.subst (laneσ k t cb))) .idM)
    (.seq (.call "gLoop3" (a3.map (fun e ↦ e.subst (laneσ k t cb))) .idM)
    (.seq (.call "gLoop4" (a4.map (fun e ↦ e.subst (laneσ k t cb))) .idM)
    (.seq (.call "gUnloop3" (a5.map (fun e ↦ e.subst (laneσ k t cb))) .idM)
      (.call "gUnloop2" (a6.map (fun e ↦ e.subst (laneσ k t cb))) .idM))))

theorem lane_subst (k t cb : Nat) :
    laneDef.body.substE (laneDef.params.zip [.lit k, .lit t, .lit cb]) = restCellσ k t cb := by
  rw [lane_body, laneBodyP_shape]; rfl

theorem rest_subst (t cb : Nat) :
    restDef.body.substE (restDef.params.zip [.lit t, .lit cb]) =
      .forRange "k" (.lit 0) (.var "K")
        (.call "gRestLane" [.var "k", .lit t, laneCb.subst (restσ t cb)] .idM) := by
  rw [rest_body, restBodyP_shape]; rfl

section rest
variable (u : String → Nat) (TB : Tables) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
  (hv : ∀ s, s ∉ ["k", "t", "cb"] → (GExpr.var s).eval env aenv = u s)

include hv in
theorem hvU (s : String) (hs : s ∉ ["k", "t", "cb"]) :
    ((List.find? (fun p ↦ p.1 == s) env).map (·.2)).getD 0 = u s := by
  have := hv s hs
  simpa [FormalRV.Symbolic.NExpr.eval] using! this

include hv in
/-- lane `k`'s second loop at trip `t` -/
theorem l2_arg_values (t cbR k : Nat) :
    (a2.map (fun e ↦ e.subst (laneσ k t (cbR + k * pW u)))).map (fun e ↦ e.eval (("k", k) :: env) aenv) =
      [u "D", u "cl", arrAt aenv "Pm1" (k * (u "P" / u "K") + t),
        u "dlogBase" + (u "K" - 1 - k) * u "dlogStride", cbR + k * pW u] := by
  rw [List.map_map]
  simp only [Function.comp_def, eval_laneσ]
  simp (disch := decide) [a2, laneBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons, hvU u aenv env hv, arrAt,
    pW, l2W, Gidney2025.HoareLoop3Coherent.spanN, Gidney2025.HoareUnloop3RecordSource.fourthWidth, u3W, recordStride]
  rfl

include hv in
/-- lane `k`'s third loop at trip `t` -/
theorem l3_arg_values (t cbR k : Nat) :
    (a3.map (fun e ↦ e.subst (laneσ k t (cbR + k * pW u)))).map (fun e ↦ e.eval (("k", k) :: env) aenv) =
      [u "w3", u "W3a", u "W3b", u "ell", arrAt aenv "Pmod" (k * (u "P" / u "K") + t),
        u "dlogBase" + (u "K" - 1 - k) * u "dlogStride",
        u "resBase" + (u "K" - 1 - k) * u "restStride", u "addrBase" + (u "K" - 1 - k) * u "restStride",
        u "ppBase" + (u "K" - 1 - k) * u "restStride", u "helpBase" + (u "K" - 1 - k) * u "restStride",
        (k * (u "P" / u "K") + t) * u "primeStride" + u "offL3c",
        Concrete.rb3 u + (k * (u "P" / u "K") + t) * rs u, cbR + k * pW u + l2W u] := by
  rw [List.map_map]
  simp only [Function.comp_def, eval_laneσ]
  simp (disch := decide) [a3, laneBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons,
    hvU u aenv env hv, pW, l2W, Gidney2025.HoareLoop3Coherent.spanN, Gidney2025.HoareUnloop3RecordSource.fourthWidth, u3W, recordStride, rs, Concrete.rb3, Nat.mul_assoc]
  all_goals rfl

include hv in
/-- lane `k`'s fourth loop at trip `t` -/
theorem l4_arg_values (t cbR k : Nat) :
    (a4.map (fun e ↦ e.subst (laneσ k t (cbR + k * pW u)))).map (fun e ↦ e.eval (("k", k) :: env) aenv) =
      [u "w4", u "W4", u "f", u "trunc", u "resBase" + (u "K" - 1 - k) * u "restStride", u "accBase",
        u "addrBase" + (u "K" - 1 - k) * u "restStride", u "ppBase" + (u "K" - 1 - k) * u "restStride",
        (k * (u "P" / u "K") + t) * u "primeStride" + u "offL4", cbR + k * pW u + l2W u + Gidney2025.HoareLoop3Coherent.spanN u] := by
  rw [List.map_map]
  simp only [Function.comp_def, eval_laneσ]
  simp (disch := decide) [a4, laneBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons,
    hvU u aenv env hv, pW, l2W, Gidney2025.HoareLoop3Coherent.spanN, Gidney2025.HoareUnloop3RecordSource.fourthWidth, u3W, recordStride, rs, Concrete.rb3, Nat.mul_assoc]
  all_goals rfl

include hv in
/-- lane `k`'s reverse third loop at trip `t` -/
theorem u3_arg_values (t cbR k : Nat) :
    (a5.map (fun e ↦ e.subst (laneσ k t (cbR + k * pW u)))).map (fun e ↦ e.eval (("k", k) :: env) aenv) =
      [u "w3", u "W3a", u "W3b", u "ell", arrAt aenv "Pmod" (k * (u "P" / u "K") + t),
        u "dlogBase" + (u "K" - 1 - k) * u "dlogStride",
        u "resBase" + (u "K" - 1 - k) * u "restStride", u "addrBase" + (u "K" - 1 - k) * u "restStride",
        u "ppBase" + (u "K" - 1 - k) * u "restStride", u "helpBase" + (u "K" - 1 - k) * u "restStride",
        (k * (u "P" / u "K") + t) * u "primeStride" + u "offL3b",
        (k * (u "P" / u "K") + t) * u "primeStride" + u "offL3c",
        (k * (u "P" / u "K") + t) * u "primeStride" + u "offL3a",
        Concrete.rb3 u + (k * (u "P" / u "K") + t) * rs u, cbR + k * pW u + l2W u + Gidney2025.HoareLoop3Coherent.spanN u + Gidney2025.HoareUnloop3RecordSource.fourthWidth u] := by
  rw [List.map_map]
  simp only [Function.comp_def, eval_laneσ]
  simp (disch := decide) [a5, laneBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons,
    hvU u aenv env hv, pW, l2W, Gidney2025.HoareLoop3Coherent.spanN, Gidney2025.HoareUnloop3RecordSource.fourthWidth, u3W, recordStride, rs, Concrete.rb3, Nat.mul_assoc]
  all_goals rfl

include hv in
/-- lane `k`'s reverse second loop at trip `t` -/
theorem u2_arg_values (t cbR k : Nat) :
    (a6.map (fun e ↦ e.subst (laneσ k t (cbR + k * pW u)))).map (fun e ↦ e.eval (("k", k) :: env) aenv) =
      [u "D", u "cl", arrAt aenv "Pm1" (k * (u "P" / u "K") + t),
        u "dlogBase" + (u "K" - 1 - k) * u "dlogStride",
        cbR + k * pW u + l2W u + Gidney2025.HoareLoop3Coherent.spanN u + Gidney2025.HoareUnloop3RecordSource.fourthWidth u + u3W u] := by
  rw [List.map_map]
  simp only [Function.comp_def, eval_laneσ]
  simp (disch := decide) [a6, laneBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons,
    hvU u aenv env hv, pW, l2W, Gidney2025.HoareLoop3Coherent.spanN, Gidney2025.HoareUnloop3RecordSource.fourthWidth, u3W, recordStride, rs, Concrete.rb3, Nat.mul_assoc]
  all_goals rfl

end rest

section rest2
variable (u : String → Nat) (TB : Tables) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
  (hv : ∀ s, s ∉ ["k", "t", "cb"] → (GExpr.var s).eval env aenv = u s)

theorem a_calls (k t cb : Nat) : ∀ x ∈ callNames (restCellσ k t cb), x ∈ g25Names := by
  intro x hx
  simp [restCellσ, callNames, CxGenvCongr.resolved, isRev, dropRev] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

variable (hu : Concrete.LaneFacts u)
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))

include hv hu hT in
/-- lane `k`'s rest at trip `t` lowers to the unit's five later calls at the lane valuation -/
theorem rest_cell_lower (G : Nat) (t cbR k : Nat) (hk : k < u "K") (ht : t < u "P" / u "K")
    (hcbR : cbR = (Concrete.rest u).sl 0 t + u "W1" * recordStride u)
    (hPm1 : arrAt aenv "Pm1" (k * (u "P" / u "K") + t) = TB.pr (k * (u "P" / u "K") + t) - 1)
    (hPmod : arrAt aenv "Pmod" (k * (u "P" / u "K") + t) = TB.pr (k * (u "P" / u "K") + t)) :
    (elabAt lGadgets aenv (G + 59) (("k", k) :: env) (restCellσ k t (cbR + k * pW u))).toBaseCom aenv (u "dim")
      (("k", k) :: env) 0 =
        some (restBodyR TB ((Concrete.lanes u).vr (Concrete.rest u) k t) aenv tb) := by
  have N := Concrete.vr_num hu k t hk ht
  have g := N.geo
  have hne (s : String) (h : s ∉ Concrete.S9) :
      (Concrete.lanes u).vr (Concrete.rest u) k t s = u s := LaneSys.vr_ne _ _ _ _ _ h
  have hi : (Concrete.lanes u).vr (Concrete.rest u) k t "i" = k * (u "P" / u "K") + t :=
    LaneSys.vr_i _ _ _ _
  have hsl : (Concrete.rest u).sl k t = (Concrete.rest u).sl 0 t + k * pW u := by
    show _ + (t * u "K" + k) * pW u = _ + (t * u "K" + 0) * pW u + k * pW u
    rw [Nat.add_mul, Nat.add_mul]; ring
  have hcb : (Concrete.lanes u).vr (Concrete.rest u) k t "cb" = (Concrete.rest u).sl k t :=
    LaneSys.vr_cb _ _ _ _
  have hstr : recordStride ((Concrete.lanes u).vr (Concrete.rest u) k t) = recordStride u := by
    unfold recordStride; rw [hne "w1" (by decide), hne "D" (by decide)]
  have hcb2 : cb2 ((Concrete.lanes u).vr (Concrete.rest u) k t) = cbR + k * pW u := by
    unfold cb2; rw [hcb, hsl, hcbR, hne "W1" (by decide), hstr]; ring
  rw [restCellσ, elab_seq]
  refine toBaseCom_seq_some aenv _ _ 0 _ _ _ _ ?_ ?_
  · rw [lane_g25_elab aenv _ _ _ (fun x hx ↦ a_calls k t (cbR + k * pW u) x (by
      simp only [restCellσ, callNames, List.mem_append] at hx ⊢; simp [hx]))]
    refine OnePrimeFramed.loop2_lower (G + 30) aenv _ _ _ _ _ _ _ g.cl2 g.clD _ ?_
    rw [l2_arg_values u aenv env hv t cbR k, hPm1, hcb2, hi, hne "D" (by decide),
      hne "cl" (by decide), LaneSys.vr_dlog]
    rfl
  have hcb3 : cb3 ((Concrete.lanes u).vr (Concrete.rest u) k t) = cbR + k * pW u + l2W u := by
    unfold cb3; rw [hcb2]; unfold l2W; rw [hne "D" (by decide), hne "cl" (by decide)]
  have hcb4 : cb4 ((Concrete.lanes u).vr (Concrete.rest u) k t) =
      cbR + k * pW u + l2W u + Gidney2025.HoareLoop3Coherent.spanN u := by
    unfold cb4; rw [hcb3]; unfold Gidney2025.HoareLoop3Coherent.spanN
    rw [hne "w3" (by decide), hne "W3a" (by decide), hne "W3b" (by decide), hne "ell" (by decide)]
  have hcb5 : cb5 ((Concrete.lanes u).vr (Concrete.rest u) k t) =
      cbR + k * pW u + l2W u + Gidney2025.HoareLoop3Coherent.spanN u + Gidney2025.HoareUnloop3RecordSource.fourthWidth u := by
    unfold cb5; rw [hcb4]; unfold Gidney2025.HoareUnloop3RecordSource.fourthWidth
    rw [hne "W4" (by decide), hne "w4" (by decide), hne "f" (by decide)]
  have hcb6 : cb6 ((Concrete.lanes u).vr (Concrete.rest u) k t) =
      cbR + k * pW u + l2W u + Gidney2025.HoareLoop3Coherent.spanN u + Gidney2025.HoareUnloop3RecordSource.fourthWidth u + u3W u := by
    unfold cb6; rw [hcb5]; unfold u3W
    rw [hne "w3" (by decide), hne "W3a" (by decide), hne "W3b" (by decide), hne "ell" (by decide)]
  have hrb : rb ((Concrete.lanes u).vr (Concrete.rest u) k t) =
      Concrete.rb3 u + (k * (u "P" / u "K") + t) * rs u := by
    rw [LaneSys.rb_vr]; rfl
  have hcalls (c : Circ) (h : ∀ x ∈ callNames c, x ∈ g25Names) := lane_g25_elab aenv (G + 58)
    (("k", k) :: env) c h
  rw [elab_seq]
  refine toBaseCom_seq_some aenv _ _ 0 _ _ _ _ ?_ ?_
  · rw [lane_g25_elab aenv _ _ _ (fun x hx ↦ by
      simp [callNames, CxGenvCongr.resolved, isRev, dropRev] at hx; subst hx; decide)]
    rw [show G + 57 = (G + 4) + 53 by omega]
    refine OnePrimeFramed.loop3_lower (G + 4) (w3v TB ((Concrete.lanes u).vr (Concrete.rest u) k t))
      aenv _ _ ?_
    rw [l3_arg_values u aenv env hv t cbR k, hPmod]
    simp (disch := decide) only [HoareLoop3CallerLayout.parameters, List.map_cons, List.map_nil, w3v, hne, hi,
      LaneSys.vr_dlog, LaneSys.vr_res, LaneSys.vr_addr, LaneSys.vr_pp, LaneSys.vr_help, hrb, hcb3]
    rfl
  rw [elab_seq]
  refine toBaseCom_seq_some aenv _ _ 0 _ _ _ _ ?_ ?_
  · rw [lane_g25_elab aenv _ _ _ (fun x hx ↦ by
      simp [callNames, CxGenvCongr.resolved, isRev, dropRev] at hx; subst hx; decide)]
    rw [show G + 56 = (G + 20) + 36 by omega]
    refine HoareLoop4LoopLowering.call_lower (G + 20) (w4v ((Concrete.lanes u).vr (Concrete.rest u) k t))
      aenv _ tb hT (by show 1 ≤ (Concrete.lanes u).vr (Concrete.rest u) k t "f"; exact N.f1) _ ?_
    rw [l4_arg_values u aenv env hv t cbR k]
    simp (disch := decide) only [HoareLoop4LoopLowering.params, HoareLoop4Admission.loopParameters,
      List.map_cons, List.map_nil, OnePrimeFramed.w4v, hne, hi, LaneSys.vr_res, LaneSys.vr_addr,
      LaneSys.vr_pp, hcb4]
    rfl
  rw [elab_seq]
  refine toBaseCom_seq_some aenv _ _ 0 _ _ _ _ ?_ ?_
  · rw [lane_g25_elab aenv _ _ _ (fun x hx ↦ by
      simp [callNames, CxGenvCongr.resolved, isRev, dropRev] at hx; subst hx; decide)]
    rw [show G + 55 = (G + 9) + 46 by omega]
    have hvk (s : String) (h : s ∉ ["k", "t", "cb"]) :
        (GExpr.var s).eval (("k", k) :: env) aenv = u s := by
      rw [var_cons _ _ _ _ _ (by intro h'; subst h'; simp at h)]; exact hv s h
    refine HoareUnloop3TopLowering.call_lower (G + 9)
      (w5v TB ((Concrete.lanes u).vr (Concrete.rest u) k t)) aenv _ tb hT
      (by show 1 ≤ (Concrete.lanes u).vr (Concrete.rest u) k t "ell"; have := N.ell2; omega)
      ⟨by rw [hvk "W4" (by decide)]; exact (hne "W4" (by decide)).symm,
        by rw [hvk "w4" (by decide)]; exact (hne "w4" (by decide)).symm,
        by rw [hvk "f" (by decide)]; exact (hne "f" (by decide)).symm⟩ (by omega) _ ?_
    rw [u3_arg_values u aenv env hv t cbR k, hPmod]
    simp (disch := decide) only [HoareUnloop3TopLowering.params, List.map_cons, List.map_nil,
      OnePrimeFramed.w5v, hne, hi, LaneSys.vr_dlog, LaneSys.vr_res, LaneSys.vr_addr, LaneSys.vr_pp,
      LaneSys.vr_help, hrb, hcb5]
    rfl
  · rw [lane_g25_elab aenv _ _ _ (fun x hx ↦ by
      simp [callNames, CxGenvCongr.resolved, isRev, dropRev] at hx; subst hx; decide)]
    rw [show G + 55 = (G + 27) + 28 by omega]
    refine OnePrimeFramed.unloop2_lower (G + 27) aenv _ _ _ _ _ _ _ g.cl2 g.clD _ ?_
    rw [u2_arg_values u aenv env hv t cbR k, hPm1, hcb6, hi, hne "D" (by decide),
      hne "cl" (by decide), LaneSys.vr_dlog]
    rfl

theorem laneCall_ground (args : List GExpr) :
    groundAfter lGadgets 60 (.call "gRestLane" args .idM) = true := by
  show groundAfter lGadgets 60 (.call "gRestLane" [] .idM) = true
  decide

/-- the rests of a trip's `n` lanes, in the parsed order -/
noncomputable def restCmdsR (u : String → Nat) (TB : Tables) (aenv : ArrEnv) (tb : Nat → Nat)
    (t n : Nat) : BaseCom (u "dim") :=
  (List.range n).foldl (fun C k ↦ .useq C
    (restBodyR TB ((Concrete.lanes u).vr (Concrete.rest u) k t) aenv tb : BaseCom (u "dim"))) .cskip

include hv hu hT in
/-- the parsed call `gRestL(t, cb)` lowers to every lane's rest at trip `t` -/
theorem rest_call_lower (G : Nat) (args : List GExpr) (t cbR : Nat)
    (hargs : args.map (fun e ↦ e.eval env aenv) = [t, cbR]) (ht : t < u "P" / u "K")
    (hcbR : cbR = (Concrete.rest u).sl 0 t + u "W1" * recordStride u)
    (hPm1 : ∀ i < u "P", arrAt aenv "Pm1" i = TB.pr i - 1)
    (hPmod : ∀ i < u "P", arrAt aenv "Pmod" i = TB.pr i) :
    (elabAt lGadgets aenv (G + 62) env (.call "gRestL" args .idM)).toBaseCom aenv (u "dim") env 0 =
      some (restCmdsR u TB aenv tb t (u "K")) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) = [.lit t, .lit cbR] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using! congrArg (List.map GExpr.lit) hargs
  rw [elab_call_idM lGadgets aenv (G + 61) env rest_find args rfl, hlit, rest_subst, elab_forRange]
  have hK : (GExpr.var "K").eval env aenv - (GExpr.lit 0).eval env aenv = u "K" := by
    rw [hv "K" (by decide)]; rfl
  rw [hK, restCmdsR]
  refine (ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (u "K") (fun k hk ↦ ?_)).trans
    (congrArg some (FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl _ _))
  rw [show (GExpr.lit 0).eval env aenv + k = k from Nat.zero_add k]
  have hg : isGround (elabAt lGadgets aenv (G + 60) (("k", k) :: env)
      (.call "gRestLane" [.var "k", .lit t, laneCb.subst (restσ t cbR)] .idM)) = true := by
    rw [elab_ge_of_groundAfter lGadgets aenv 60 _ _ (laneCall_ground _) (by omega)]
    exact isGround_of_groundAfter lGadgets aenv 60 _ (laneCall_ground _) _
  have hi : k * (u "P" / u "K") + t < u "P" := by
    have := hu.KP
    have h1 := Nat.mul_le_mul_right (u "P" / u "K") (show k + 1 ≤ u "K" by omega)
    rw [Nat.succ_mul] at h1; omega
  rw [FormalRV.QParamSpec.Hoare.toBaseCom_env_congr _ hg _ aenv env (("k", k) :: env) 0]
  have hcbk : (laneCb.subst (restσ t cbR)).eval (("k", k) :: env) aenv = cbR + k * pW u := by
    rw [eval_restσ]
    simp (disch := decide) [laneCb, restBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons,
      hvU u aenv env hv, pW, l2W, Gidney2025.HoareLoop3Coherent.spanN, Gidney2025.HoareUnloop3RecordSource.fourthWidth, u3W, recordStride]
  have hlitk : [GExpr.var "k", .lit t, laneCb.subst (restσ t cbR)].map
      (fun e ↦ GExpr.lit (e.eval (("k", k) :: env) aenv)) = [.lit k, .lit t, .lit (cbR + k * pW u)] := by
    simp only [List.map_cons, List.map_nil, hcbk]
    rfl
  rw [elab_call_idM lGadgets aenv (G + 59) _ lane_find _ rfl, hlitk, lane_subst]
  exact rest_cell_lower u TB aenv env tb hv hu hT G t cbR k hk ht hcbR (hPm1 _ hi) (hPmod _ hi)

end rest2

#verify_clean rest_call_lower

end FormalRV.Audit.Gidney2025Fixed.Lanes
