import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeReq
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeCoherentInput

/-!
# Parsed columns of the framed `gOnePrime` row

This module names the framed `gOnePrime` row's columns as parsed: one family `ofam` over the spectator word
`z`, the exponent `y` and the accumulator `a`, whose `assumes` writer `oIn` names every wire and whose
`ensures` writer `oOut` leaves this prime's records unnamed. `core` gives the seventeen slices below the
records, and `oprow_assumes` and `oprow_ensures` check the parsed clauses against these definitions.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open HoarePrimeCoherentInput (amplitudeIndex)

/-- `dlogBase + 3(D+2)`, `accBase + 3(f+2)`, `accBase + 3(f+1)`, `expBase + m` -/
def e3D : SExpr := .add (.var "dlogBase") (.mul (.lit 3) (.add (.var "D") (.lit 2)))
def e3f2 : SExpr := .add (.var "accBase") (.mul (.lit 3) (.add (.var "f") (.lit 2)))
def e3f1 : SExpr := .add (.var "accBase") (.mul (.lit 3) (.add (.var "f") (.lit 1)))
def eM : SExpr := .add (.var "expBase") (.var "m")
/-- the records of this and later primes, and the saved records' bases -/
def cwE (n : SExpr) : SExpr := .app "cWidthPrimes" [n]
def cwPi : SExpr := cwE (.sub (.var "P") (.var "i"))
def rsE : SExpr := .add (.mul (.sub (.var "W3a") (.lit 2)) (.var "W3b")) (.lit 2)
def rbE (k : SExpr) : SExpr := .add (.var "recBase") (.mul k rsE)

/-- the spectator slice `z >> lo` on `[lo, hi)` -/
def zs (lo hi : SExpr) : Writer := .ketE ((SExpr.var "z").shr lo) (.range .q lo hi)
/-- a clean contiguous and a clean stride-3 band -/
def clr (lo hi : SExpr) : Writer := .ketConst false (.range .q lo hi)
def clr3 (lo hi : SExpr) : Writer := .ketConst false (.strided .q lo hi (.lit 3))

/-- the seventeen slices below the records: `d` on the dlog rail, `e` on the accumulator rail -/
def core (d e : SExpr) : Writer :=
  ((((((((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "expBase"))).tensor
    (.ketE (.var "y") (.range .q (.var "expBase") eM))).tensor
    (zs eM (.var "dlogBase"))).tensor
    (clr3 (.var "dlogBase") e3D)).tensor
    (.ketE d (.strided .q (.add (.var "dlogBase") (.lit 1)) (.add e3D (.lit 1)) (.lit 3)))).tensor
    (clr3 (.add (.var "dlogBase") (.lit 2)) (.add e3D (.lit 2)))).tensor
    (zs e3D (.var "accBase"))).tensor
    (clr3 (.var "accBase") e3f2)).tensor
    (.ketE e (.strided .q (.add (.var "accBase") (.lit 1)) (.add e3f1 (.lit 1)) (.lit 3)))).tensor
    (.ketConst false (.one .q (.add e3f1 (.lit 1))))).tensor
    (clr3 (.add (.var "accBase") (.lit 2)) (.add e3f2 (.lit 2)))).tensor
    (zs e3f2 (.var "resBase"))).tensor
    (clr (.var "resBase") (.var "helpBase"))).tensor
    (clr (.var "helpBase") (.var "addrBase"))).tensor
    (clr (.var "addrBase") (.var "ppBase"))).tensor
    (clr (.var "ppBase") (.var "top"))).tensor
    (zs (.var "top") (.var "cb"))

/-- the `assumes` writer: this and every later prime's records clean -/
def oIn : Writer :=
  ((((core (.app "dlogAfter" [.var "i", .var "y"]) (.var "a")).tensor
    (clr (.var "cb") (.add (.var "cb") cwPi))).tensor
    (zs (.add (.var "cb") cwPi) (rbE (.var "i")))).tensor
    (clr (rbE (.var "i")) (.var "recTop"))).tensor
    (zs (.var "recTop") (.var "dim"))

/-- the `ensures` writer: the next dlog word, the accumulator plus the prime's contributions
modulo `trunc`, and this prime's records unnamed -/
def oOut : Writer :=
  ((((core (.app "dlogAfter" [.add (.var "i") (.lit 1), .var "y"])
      (.mod (.add (.var "a") (.app "accContrib" [.var "i", .app "resAt" [.var "i", .var "y"]]))
        (.var "trunc"))).tensor
    (clr (.add (.var "cb") (cwE (.lit 1))) (.add (.var "cb") cwPi))).tensor
    (zs (.add (.var "cb") cwPi) (rbE (.var "i")))).tensor
    (clr (rbE (.add (.var "i") (.lit 1))) (.var "recTop"))).tensor
    (zs (.var "recTop") (.var "dim"))

/-- the accumulator's range (every word modulo `trunc`); the family's amplitude index is
`HoarePrimeCoherentInput.amplitudeIndex` -/
def aBnd : SExpr := .var "trunc"

/-- the row's family: `Σ z < 2^dim . Σ y < 2^m . Σ a < aBnd . α(amplitudeIndex) · |w⟩` -/
def ofam (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim")) (.sum "y" (.pow (.lit 2) (.var "m"))
    (.sum "a" aBnd (.smul (.amp "α" amplitudeIndex) (.w w))))

theorem oprow_binders : oprow.binders = [("α", none)] := rfl
theorem oprow_given : oprow.given = none := rfl
theorem oprow_assumes : oprow.assumes = some { ket := ofam oIn } := rfl
theorem oprow_ensures : oprow.ensures = some { ket := ofam oOut } := rfl
theorem oIn_basis : isBasisWriter oIn = true := rfl
theorem oOut_basis : isBasisWriter oOut = true := rfl

end FormalRV.Audit.Gidney2025.OnePrimeFramed
