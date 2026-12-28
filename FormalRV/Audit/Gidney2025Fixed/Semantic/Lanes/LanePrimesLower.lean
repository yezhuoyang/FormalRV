import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRestLower

/-!
# The lane prime loop, lowered

`gPrimesL(cb)`: the first trip's window loop and rests, then trips `1 .. Lp-1`, then the tail's
window loop. Its parsed call lowers to a command that evaluates as the lane prime loop's command
`primesCmd` (`primes_call_lower`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some)
open CxGenvCongr (callNames)
open OnePrimeFramed (pW)
open HoareDlogTables (Tables)
open HoareLoop1LookupContract (recordStride)

/-- `gPrimesL`'s parsed body, verbatim -/
def primesBodyP : Circ :=
  Circ.seq
     (Circ.call
       "gWin"
       [GExpr.add
          (GExpr.mul
            (GExpr.add
              (GExpr.add (GExpr.var "P") (GExpr.var "K"))
              (GExpr.lit 1))
            (GExpr.var "primeStride"))
          (GExpr.var "offL1"),
        GExpr.var "primeStride",
        GExpr.mul
          (GExpr.div (GExpr.var "P") (GExpr.var "K"))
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
                          (GExpr.mul (GExpr.lit 2) (GExpr.var "D")))
                        (GExpr.lit 2)))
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
                (GExpr.lit 2)))),
        GExpr.var "cb"]
       (MapExpr.gen (GExpr.var "#i")))
     (Circ.seq
       (Circ.call
         "gRestL"
         [GExpr.lit 0,
          GExpr.add
            (GExpr.add
              (GExpr.var "cb")
              (GExpr.sub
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
                (GExpr.var "cb")))
            (GExpr.mul
              (GExpr.var "W1")
              (GExpr.sub
                (GExpr.add
                  (GExpr.sub
                    (GExpr.pow (GExpr.lit 2) (GExpr.var "w1"))
                    (GExpr.var "w1"))
                  (GExpr.mul (GExpr.lit 2) (GExpr.var "D")))
                (GExpr.lit 2)))]
         (MapExpr.gen (GExpr.var "#i")))
       (Circ.seq
         (Circ.forRange
           "t"
           (GExpr.lit 1)
           (GExpr.div (GExpr.var "P") (GExpr.var "K"))
           (Circ.seq
             (Circ.call
               "gWin"
               [GExpr.add
                  (GExpr.mul
                    (GExpr.var "t")
                    (GExpr.var "primeStride"))
                  (GExpr.var "offL1"),
                GExpr.mul
                  (GExpr.div (GExpr.var "P") (GExpr.var "K"))
                  (GExpr.var "primeStride"),
                GExpr.mul
                  (GExpr.div (GExpr.var "P") (GExpr.var "K"))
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
                        (GExpr.lit 2)))),
                GExpr.add
                  (GExpr.var "cb")
                  (GExpr.mul
                    (GExpr.var "t")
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
                          (GExpr.lit 2)))))]
               (MapExpr.gen (GExpr.var "#i")))
             (Circ.call
               "gRestL"
               [GExpr.var "t",
                GExpr.add
                  (GExpr.add
                    (GExpr.add
                      (GExpr.var "cb")
                      (GExpr.sub
                        (GExpr.add
                          (GExpr.var "recBase")
                          (GExpr.mul
                            (GExpr.mul
                              (GExpr.var "K")
                              (GExpr.var "W1"))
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
                        (GExpr.var "cb")))
                    (GExpr.mul
                      (GExpr.mul (GExpr.var "t") (GExpr.var "K"))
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
                            (GExpr.lit 2))))))
                  (GExpr.mul
                    (GExpr.var "W1")
                    (GExpr.sub
                      (GExpr.add
                        (GExpr.sub
                          (GExpr.pow (GExpr.lit 2) (GExpr.var "w1"))
                          (GExpr.var "w1"))
                        (GExpr.mul (GExpr.lit 2) (GExpr.var "D")))
                      (GExpr.lit 2)))]
               (MapExpr.gen (GExpr.var "#i")))))
         (Circ.call
           "gWin"
           [GExpr.add
              (GExpr.mul
                (GExpr.add (GExpr.var "P") (GExpr.lit 1))
                (GExpr.var "primeStride"))
              (GExpr.var "offL1"),
            GExpr.var "primeStride",
            GExpr.mul
              (GExpr.var "W1")
              (GExpr.sub
                (GExpr.add
                  (GExpr.sub
                    (GExpr.pow (GExpr.lit 2) (GExpr.var "w1"))
                    (GExpr.var "w1"))
                  (GExpr.mul (GExpr.lit 2) (GExpr.var "D")))
                (GExpr.lit 2)),
            GExpr.add
              (GExpr.var "cb")
              (GExpr.sub (GExpr.var "recBase") (GExpr.var "cb"))]
           (MapExpr.gen (GExpr.var "#i")))))

/-- `gPrimesL`'s parsed definition -/
def primesDef : GadgetDef := (GadgetEnv.find lGadgets "gPrimesL").getD ⟨"", [], .skip, ""⟩

theorem primes_find : GadgetEnv.find lGadgets "gPrimesL" = some primesDef := rfl
theorem primes_params : primesDef.params = ["cb"] := rfl
theorem primes_body : primesDef.body = primesBodyP := rfl

/-- the five calls' arguments and the trip loop's bounds -/
def p1 : List GExpr := match primesBodyP with | .seq (.call _ a _) _ => a | _ => []
def p2 : List GExpr := match primesBodyP with | .seq _ (.seq (.call _ a _) _) => a | _ => []
def pLo : GExpr := match primesBodyP with | .seq _ (.seq _ (.seq (.forRange _ lo _ _) _)) => lo | _ => .lit 0
def pHi : GExpr := match primesBodyP with | .seq _ (.seq _ (.seq (.forRange _ _ hi _) _)) => hi | _ => .lit 0
def p3 : List GExpr := match primesBodyP with
  | .seq _ (.seq _ (.seq (.forRange _ _ _ (.seq (.call _ a _) _)) _)) => a | _ => []
def p4 : List GExpr := match primesBodyP with
  | .seq _ (.seq _ (.seq (.forRange _ _ _ (.seq _ (.call _ a _))) _)) => a | _ => []
def p5 : List GExpr := match primesBodyP with | .seq _ (.seq _ (.seq _ (.call _ a _))) => a | _ => []

theorem primesBodyP_shape : primesBodyP =
    .seq (.call "gWin" p1 .idM) (.seq (.call "gRestL" p2 .idM)
      (.seq (.forRange "t" pLo pHi (.seq (.call "gWin" p3 .idM) (.call "gRestL" p4 .idM)))
        (.call "gWin" p5 .idM))) := rfl

/-- the substitution of `gPrimesL`'s argument -/
def primesσ (cb : Nat) : List (String × GExpr) := [("cb", .lit cb)]

theorem eval_primesσ (cb : Nat) (env : VarEnv) (aenv : ArrEnv) (e : GExpr) :
    (e.subst (primesσ cb)).eval env aenv = e.eval (("cb", cb) :: env) aenv := by
  rw [FormalRV.Contract.CircIR.eval_subst]; rfl

section args
variable (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
  (hv : ∀ s, s ∉ ["t", "cb"] → (GExpr.var s).eval env aenv = u s)

include hv in
theorem hvP (s : String) (hs : s ∉ ["t", "cb"]) :
    ((List.find? (fun p ↦ p.1 == s) env).map (·.2)).getD 0 = u s := by
  have := hv s hs
  simpa [FormalRV.Symbolic.NExpr.eval] using! this

include hv in
theorem p1_values (cb : Nat) :
    (p1.map (fun e ↦ e.subst (primesσ cb))).map (fun e ↦ e.eval env aenv) =
      [(u "P" + u "K" + 1) * u "primeStride" + u "offL1", u "primeStride",
        u "P" / u "K" * pW u, cb] := by
  rw [List.map_map]
  simp only [Function.comp_def, eval_primesσ]
  simp (disch := decide) [p1, primesBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons,
    hvP u aenv env hv, pW, OnePrimeFramed.l2W, Gidney2025.HoareLoop3Coherent.spanN, Gidney2025.HoareUnloop3RecordSource.fourthWidth,
    OnePrimeFramed.u3W, recordStride, Nat.mul_assoc]
  all_goals rfl

include hv in
theorem p2_values (cb : Nat) :
    (p2.map (fun e ↦ e.subst (primesσ cb))).map (fun e ↦ e.eval env aenv) =
      [0, cb + (u "recBase" + u "K" * (u "W1" * recordStride u) - cb) +
        u "W1" * recordStride u] := by
  rw [List.map_map]
  simp only [Function.comp_def, eval_primesσ]
  simp (disch := decide) [p2, primesBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons,
    hvP u aenv env hv, pW, OnePrimeFramed.l2W, Gidney2025.HoareLoop3Coherent.spanN, Gidney2025.HoareUnloop3RecordSource.fourthWidth,
    OnePrimeFramed.u3W, recordStride, Nat.mul_assoc]
  all_goals rfl

include hv in
theorem p3_values (cb t : Nat) :
    (p3.map (fun e ↦ e.subst (primesσ cb))).map (fun e ↦ e.eval (("t", t) :: env) aenv) =
      [t * u "primeStride" + u "offL1", u "P" / u "K" * u "primeStride", u "P" / u "K" * pW u,
        cb + t * pW u] := by
  rw [List.map_map]
  simp only [Function.comp_def, eval_primesσ]
  simp (disch := decide) [p3, primesBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons,
    hvP u aenv env hv, pW, OnePrimeFramed.l2W, Gidney2025.HoareLoop3Coherent.spanN, Gidney2025.HoareUnloop3RecordSource.fourthWidth,
    OnePrimeFramed.u3W, recordStride, Nat.mul_assoc]
  all_goals rfl

include hv in
theorem p4_values (cb t : Nat) :
    (p4.map (fun e ↦ e.subst (primesσ cb))).map (fun e ↦ e.eval (("t", t) :: env) aenv) =
      [t, cb + (u "recBase" + u "K" * (u "W1" * recordStride u) - cb) + t * (u "K" * pW u) +
        u "W1" * recordStride u] := by
  rw [List.map_map]
  simp only [Function.comp_def, eval_primesσ]
  simp (disch := decide) [p4, primesBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons,
    hvP u aenv env hv, pW, OnePrimeFramed.l2W, Gidney2025.HoareLoop3Coherent.spanN, Gidney2025.HoareUnloop3RecordSource.fourthWidth,
    OnePrimeFramed.u3W, recordStride, Nat.mul_assoc]
  all_goals rfl

include hv in
theorem p5_values (cb : Nat) :
    (p5.map (fun e ↦ e.subst (primesσ cb))).map (fun e ↦ e.eval env aenv) =
      [(u "P" + 1) * u "primeStride" + u "offL1", u "primeStride", u "W1" * recordStride u,
        cb + (u "recBase" - cb)] := by
  rw [List.map_map]
  simp only [Function.comp_def, eval_primesσ]
  simp (disch := decide) [p5, primesBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons,
    hvP u aenv env hv, pW, OnePrimeFramed.l2W, Gidney2025.HoareLoop3Coherent.spanN, Gidney2025.HoareUnloop3RecordSource.fourthWidth,
    OnePrimeFramed.u3W, recordStride, Nat.mul_assoc]
  all_goals rfl

include hv in
theorem pLo_value (cb : Nat) : (pLo.subst (primesσ cb)).eval env aenv = 1 := by
  rw [eval_primesσ]; rfl

include hv in
theorem pHi_value (cb : Nat) : (pHi.subst (primesσ cb)).eval env aenv = u "P" / u "K" := by
  rw [eval_primesσ]
  simp (disch := decide) [pHi, primesBodyP, FormalRV.Symbolic.NExpr.eval, List.find?_cons,
    hvP u aenv env hv]

end args

theorem tripCell_ground : groundAfter lGadgets 63
    (.seq (.call "gWin" (p3.map (fun e ↦ e.subst [])) .idM) (.call "gRestL" [] .idM)) = true := by
  show groundAfter lGadgets 63 (.seq (.call "gWin" [] .idM) (.call "gRestL" [] .idM)) = true
  decide

/-- the lane prime loop in the parsed order: the first trip, trips `1 .. Lp-1`, the tail -/
noncomputable def primesCmdR (u : String → Nat) (TB : Tables) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (u "dim") :=
  .useq (((Concrete.trips u).trip (Concrete.rest u) 0).tripCmd (u "bufBase") aenv (u "W1"))
    (.useq (restCmdsR u TB aenv tb 0 (u "K"))
      (.useq (ExE.comAsc (fun k ↦ .useq
          (((Concrete.trips u).trip (Concrete.rest u) (1 + k)).tripCmd (u "bufBase") aenv (u "W1"))
          (restCmdsR u TB aenv tb (1 + k) (u "K"))) (u "P" / u "K" - 1))
        ((Concrete.trips u).tail.tripCmd (u "bufBase") aenv (u "W1"))))

/-- the rests in the parsed order evaluate as the lanes' rests -/
theorem restCmdsR_eval (u : String → Nat) (TB : Tables) (aenv : ArrEnv) (tb : Nat → Nat) (t : Nat) :
    ∀ n (ρ : DensityMat (u "dim")), c_eval (restCmdsR u TB aenv tb t n) ρ =
      c_eval (((Concrete.trips u).trip (Concrete.rest u) t).restCmds (Concrete.rest u) t TB aenv tb n) ρ
  | 0, ρ => rfl
  | n + 1, ρ => by
    have hs : c_eval (restCmdsR u TB aenv tb t (n + 1)) ρ =
        c_eval (restBodyR TB ((Concrete.lanes u).vr (Concrete.rest u) n t) aenv tb :
          BaseCom (u "dim")) (c_eval (restCmdsR u TB aenv tb t n) ρ) := by
      simp only [restCmdsR, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    exact hs.trans ((congrArg (fun σ ↦ c_eval (restBodyR TB ((Concrete.lanes u).vr
      (Concrete.rest u) n t) aenv tb : BaseCom (u "dim")) σ) (restCmdsR_eval u TB aenv tb t n ρ)).trans
        ((restBodyR_eval TB _ aenv tb _).trans (LaneSys.restCmds_succ _ _ _ _ _ _ _ _).symm))

/-- trips `0 .. m` are trip `0`, then trips `1 .. m` -/
theorem trips_shift (u : String → Nat) (TB : Tables) (aenv : ArrEnv) (tb : Nat → Nat) (buf : Nat) :
    ∀ m (ρ : DensityMat (u "dim")),
      c_eval ((Concrete.trips u).trips (Concrete.rest u) TB buf aenv tb (m + 1)) ρ =
        c_eval (ExE.comAsc (fun k ↦ (Concrete.trips u).tripRest (Concrete.rest u) TB buf aenv tb (1 + k)) m)
          (c_eval ((Concrete.trips u).tripRest (Concrete.rest u) TB buf aenv tb 0) ρ)
  | 0, ρ => LaneTrips.trips_succ (Concrete.trips u) (Concrete.rest u) TB buf aenv tb 0 ρ
  | m + 1, ρ => by
    refine (LaneTrips.trips_succ (Concrete.trips u) (Concrete.rest u) TB buf aenv tb (m + 1) ρ).trans
      ((congrArg _ (trips_shift u TB aenv tb buf m ρ)).trans ?_)
    change _ = c_eval ((Concrete.trips u).tripRest (Concrete.rest u) TB buf aenv tb (1 + m)) _
    rw [Nat.add_comm 1 m]

/-- the lane prime loop in the parsed order evaluates as the lane prime loop -/
theorem primesCmdR_eval (u : String → Nat) (hu : Concrete.LaneFacts u) (TB : Tables) (aenv : ArrEnv)
    (tb : Nat → Nat) (ρ : DensityMat (u "dim")) :
    c_eval (primesCmdR u TB aenv tb) ρ =
      c_eval ((Concrete.trips u).primesCmd (Concrete.rest u) TB (u "bufBase") aenv tb) ρ := by
  have hLp := Concrete.Lp_pos hu
  obtain ⟨m, hm⟩ : ∃ m, u "P" / u "K" = m + 1 := ⟨u "P" / u "K" - 1, by omega⟩
  have hR : (Concrete.rest u).Lp = m + 1 := hm
  have hcells : ∀ n (σ : DensityMat (u "dim")),
      c_eval (ExE.comAsc (fun k ↦ (Com.useq
          (((Concrete.trips u).trip (Concrete.rest u) (1 + k)).tripCmd (u "bufBase") aenv (u "W1"))
          (restCmdsR u TB aenv tb (1 + k) (u "K")) : BaseCom (u "dim"))) n) σ =
        c_eval (ExE.comAsc (fun k ↦ (Concrete.trips u).tripRest (Concrete.rest u) TB (u "bufBase")
          aenv tb (1 + k)) n) σ := by
    intro n
    induction n with
    | zero => intro σ; rfl
    | succ n ih =>
      intro σ
      exact (congrArg (fun τ ↦ c_eval (restCmdsR u TB aenv tb (1 + n) (u "K"))
        (c_eval (((Concrete.trips u).trip (Concrete.rest u) (1 + n)).tripCmd (u "bufBase") aenv
          (u "W1")) τ)) (ih σ)).trans (restCmdsR_eval u TB aenv tb (1 + n) (u "K") _)
  have hfirst : c_eval (restCmdsR u TB aenv tb 0 (u "K"))
      (c_eval (((Concrete.trips u).trip (Concrete.rest u) 0).tripCmd (u "bufBase") aenv (u "W1")) ρ) =
      c_eval ((Concrete.trips u).tripRest (Concrete.rest u) TB (u "bufBase") aenv tb 0) ρ :=
    restCmdsR_eval u TB aenv tb 0 (u "K") _
  have hloop : c_eval (ExE.comAsc (fun k ↦ (Com.useq
          (((Concrete.trips u).trip (Concrete.rest u) (1 + k)).tripCmd (u "bufBase") aenv (u "W1"))
          (restCmdsR u TB aenv tb (1 + k) (u "K")) : BaseCom (u "dim"))) (u "P" / u "K" - 1))
        (c_eval (restCmdsR u TB aenv tb 0 (u "K")) (c_eval (((Concrete.trips u).trip
          (Concrete.rest u) 0).tripCmd (u "bufBase") aenv (u "W1")) ρ)) =
      c_eval ((Concrete.trips u).trips (Concrete.rest u) TB (u "bufBase") aenv tb
        (Concrete.rest u).Lp) ρ := by
    rw [hR, trips_shift u TB aenv tb (u "bufBase") m ρ, show u "P" / u "K" - 1 = m by omega,
      hcells, hfirst]
  exact congrArg (fun τ ↦ c_eval ((Concrete.trips u).tail.tripCmd (u "bufBase") aenv (u "W1")) τ)
    hloop

section lower
variable (u : String → Nat) (hu : Concrete.LaneFacts u) (TB : Tables) (aenv : ArrEnv) (env : VarEnv)
  (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s)
  (hPm1 : ∀ i < u "P", arrAt aenv "Pm1" i = TB.pr i - 1)
  (hPmod : ∀ i < u "P", arrAt aenv "Pmod" i = TB.pr i)

theorem primes_subst (cb : Nat) : primesDef.body.substE (primesDef.params.zip [.lit cb]) =
    .seq (.call "gWin" (p1.map (fun e ↦ e.subst (primesσ cb))) .idM)
      (.seq (.call "gRestL" (p2.map (fun e ↦ e.subst (primesσ cb))) .idM)
        (.seq (.forRange "t" (pLo.subst (primesσ cb)) (pHi.subst (primesσ cb))
            (.seq (.call "gWin" (p3.map (fun e ↦ e.subst (primesσ cb))) .idM)
              (.call "gRestL" (p4.map (fun e ↦ e.subst (primesσ cb))) .idM)))
          (.call "gWin" (p5.map (fun e ↦ e.subst (primesσ cb))) .idM))) := by
  rw [primes_body, primesBodyP_shape]; rfl

include hu hT hv hPm1 hPmod in
/-- the parsed call `gPrimesL(cb)` lowers to the lane prime loop in the parsed order -/
theorem primes_call_lower (G : Nat) (cbE : GExpr) (hcb : cbE.eval env aenv = u "cb") :
    (elabAt lGadgets aenv (G + 68) env (.call "gPrimesL" [cbE] .idM)).toBaseCom aenv (u "dim") env 0 =
      some (primesCmdR u TB aenv tb) := by
  have := hu.top_cb; have := hu.cb_rec
  have hLp := Concrete.Lp_pos hu
  have hD1 : 1 ≤ u "D" := by have := hu.D2; omega
  have hpS : ∀ s ∈ winNames, (GExpr.var s).eval env aenv = u s :=
    fun s hs ↦ hv s (by rintro rfl; simp [winNames] at hs)
  have hvt (x : Nat) : ∀ s ∈ winNames, (GExpr.var s).eval (("t", x) :: env) aenv = u s :=
    fun s hs ↦ by
      rw [var_cons _ _ _ _ _ (by intro h; subst h; simp [winNames] at hs)]
      exact hv s (by rintro rfl; simp [winNames] at hs)
  have hvr : ∀ s, s ∉ ["k", "t", "cb"] → (GExpr.var s).eval env aenv = u s :=
    fun s hs ↦ hv s (by rintro rfl; simp at hs)
  have hvrt (x : Nat) : ∀ s, s ∉ ["k", "t", "cb"] → (GExpr.var s).eval (("t", x) :: env) aenv = u s :=
    fun s hs ↦ by
      rw [var_cons _ _ _ _ _ (by intro h; subst h; simp at hs)]
      exact hv s (by rintro rfl; simp at hs)
  have hvP : ∀ s, s ∉ ["t", "cb"] → (GExpr.var s).eval env aenv = u s :=
    fun s hs ↦ hv s (by rintro rfl; simp at hs)
  have hlit : [cbE].map (fun e ↦ GExpr.lit (e.eval env aenv)) = [.lit (u "cb")] := by
    simp only [List.map_cons, List.map_nil, hcb]
  rw [elab_call_idM lGadgets aenv (G + 67) env primes_find [cbE] rfl, hlit, primes_subst]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv _ env 0 _ _ _ _
    (win_call_lower ((Concrete.trips u).trip (Concrete.rest u) 0) aenv env hpS rfl (G + 28) _ _ _ _ _
      (p1_values u aenv env hvP (u "cb")) hD1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun k _ ↦ by
        show (if (0 : Nat) = 0 then (u "P" + u "K" + 1 + k) * u "primeStride" + u "offL1"
          else (k * (u "P" / u "K") + 0) * u "primeStride" + u "offL1") = _
        rw [ite_eq_left rfl]; ring)
      (fun k _ ↦ by show u "cb" + (k * (u "P" / u "K") + 0) * pW u = _; ring)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv _ env 0 _ _ _ _
    (rest_call_lower u TB aenv env tb hvr hu hT (G + 3) _ 0 _ (p2_values u aenv env hvP (u "cb"))
      hLp (by show _ = u "recBase" + u "K" * (u "W1" * recordStride u) + (0 * u "K" + 0) * pW u + _
              have hrb : u "cb" ≤ u "recBase" + u "K" * (u "W1" * recordStride u) := by omega
              omega) hPm1 hPmod) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv _ env 0 _ _ _ _ ?_
    (win_call_lower (Concrete.trips u).tail aenv env hpS rfl (G + 26) _ _ _ _ _
      (p5_values u aenv env hvP (u "cb")) hD1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun k _ ↦ by show (u "P" + 1 + k) * u "primeStride" + u "offL1" = _; ring)
      (fun k _ ↦ by
        show u "recBase" + k * (u "W1" * recordStride u) = u "cb" + (u "recBase" - u "cb") + _
        omega))
  rw [elab_forRange, pLo_value u aenv env hvP, pHi_value u aenv env hvP]
  refine ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (u "P" / u "K" - 1) (fun k hk ↦ ?_)
  have hg : isGround (elabAt lGadgets aenv (G + 63) (("t", 1 + k) :: env)
      (.seq (.call "gWin" (p3.map (fun e ↦ e.subst (primesσ (u "cb")))) .idM)
        (.call "gRestL" (p4.map (fun e ↦ e.subst (primesσ (u "cb")))) .idM))) = true := by
    have hc : groundAfter lGadgets 63 (.seq (.call "gWin" (p3.map (fun e ↦ e.subst (primesσ (u "cb")))) .idM)
        (.call "gRestL" (p4.map (fun e ↦ e.subst (primesσ (u "cb")))) .idM)) = true := by
      show groundAfter lGadgets 63 (.seq (.call "gWin" [] .idM) (.call "gRestL" [] .idM)) = true
      decide
    rw [elab_ge_of_groundAfter lGadgets aenv 63 _ _ hc (by omega)]
    exact isGround_of_groundAfter lGadgets aenv 63 _ hc _
  rw [FormalRV.QParamSpec.Hoare.toBaseCom_env_congr _ hg _ aenv env (("t", 1 + k) :: env) 0,
    elab_seq]
  have ht : 1 + k < u "P" / u "K" := by omega
  refine toBaseCom_seq_some aenv _ _ 0 _ _ _ _
    (win_call_lower ((Concrete.trips u).trip (Concrete.rest u) (1 + k)) aenv _ (hvt (1 + k)) rfl (G + 24)
      _ _ _ _ _ (p3_values u aenv env hvP (u "cb") (1 + k)) hD1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
      (fun j _ ↦ by
        show (if 1 + k = 0 then (u "P" + u "K" + 1 + j) * u "primeStride" + u "offL1"
          else (j * (u "P" / u "K") + (1 + k)) * u "primeStride" + u "offL1") = _
        rw [ite_eq_right (by omega)]; ring)
      (fun j _ ↦ by show u "cb" + (j * (u "P" / u "K") + (1 + k)) * pW u = _; ring)) ?_
  exact rest_call_lower u TB aenv _ tb (hvrt (1 + k)) hu hT G _ (1 + k) _
    (p4_values u aenv env hvP (u "cb") (1 + k)) ht
    (by
      show _ = u "recBase" + u "K" * (u "W1" * recordStride u) + ((1 + k) * u "K" + 0) * pW u + _
      have hrb : u "cb" ≤ u "recBase" + u "K" * (u "W1" * recordStride u) := by omega
      have : (1 + k) * (u "K" * pW u) = ((1 + k) * u "K" + 0) * pW u := by ring
      omega) hPm1 hPmod

end lower

#verify_clean primes_call_lower
#verify_clean primesCmdR_eval

end FormalRV.Audit.Gidney2025Fixed.Lanes
