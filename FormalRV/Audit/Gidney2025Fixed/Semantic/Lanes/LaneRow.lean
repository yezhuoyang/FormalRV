import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesRowFinal

/-!
# The writers of the lane program's prime loop

`gPrimesL`'s `assumes` and `ensures` are `gPrimes`'s with the lanes' extra registers clean on both
sides: the lanes' dlog area above the main dlog register, `[dlogBase + 3(D+2), accBase)`, and the
buffer between the accumulator and the rest blocks, `[accBase + 3(f+2), resBase)`. Everything
else is `gPrimes`'s writer, segment for segment (`coreL`, `pInL`, `pOutL`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Audit.Gidney2025.OnePrimeFramed (e3D e3f2 e3f1 eM zs clr clr3 cwE)
open FormalRV.Audit.Gidney2025.PrimesFramed (e3mb)

/-- `gOnePrime`'s seventeen slices below the records, with the lanes' extra registers clean: `d` on
the dlog rail, `e` on the accumulator rail -/
def coreL (d e : SExpr) : Writer :=
  ((((((((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "expBase"))).tensor
    (.ketE (.var "y") (.range .q (.var "expBase") eM))).tensor
    (zs eM (.var "dlogBase"))).tensor
    (clr3 (.var "dlogBase") e3D)).tensor
    (.ketE d (.strided .q (.add (.var "dlogBase") (.lit 1)) (.add e3D (.lit 1)) (.lit 3)))).tensor
    (clr3 (.add (.var "dlogBase") (.lit 2)) (.add e3D (.lit 2)))).tensor
    (clr e3D (.var "accBase"))).tensor
    (clr3 (.var "accBase") e3f2)).tensor
    (.ketE e (.strided .q (.add (.var "accBase") (.lit 1)) (.add e3f1 (.lit 1)) (.lit 3)))).tensor
    (.ketConst false (.one .q (.add e3f1 (.lit 1))))).tensor
    (clr3 (.add (.var "accBase") (.lit 2)) (.add e3f2 (.lit 2)))).tensor
    (clr e3f2 (.var "resBase"))).tensor
    (clr (.var "resBase") (.var "helpBase"))).tensor
    (clr (.var "helpBase") (.var "addrBase"))).tensor
    (clr (.var "addrBase") (.var "ppBase"))).tensor
    (clr (.var "ppBase") (.var "top"))).tensor
    (zs (.var "top") (.var "cb"))

/-- the `assumes` writer: every record and the lanes' extra registers clean, the accumulator's
first `maskBits` cells `s` -/
def pInL : Writer :=
  ((((((((((((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "expBase"))).tensor
    (.ketE (.var "y") (.range .q (.var "expBase") eM))).tensor
    (zs eM (.var "dlogBase"))).tensor
    (clr3 (.var "dlogBase") e3D)).tensor
    (clr3 (.add (.var "dlogBase") (.lit 1)) (.add e3D (.lit 1)))).tensor
    (clr3 (.add (.var "dlogBase") (.lit 2)) (.add e3D (.lit 2)))).tensor
    (clr e3D (.var "accBase"))).tensor
    (clr3 (.var "accBase") e3f2)).tensor
    (.ketE (.var "s") (.strided .q (.add (.var "accBase") (.lit 1)) (.add e3mb (.lit 1))
      (.lit 3)))).tensor
    (clr3 (.add e3mb (.lit 1)) (.add e3f2 (.lit 1)))).tensor
    (clr3 (.add (.var "accBase") (.lit 2)) (.add e3f2 (.lit 2)))).tensor
    (clr e3f2 (.var "resBase"))).tensor
    (clr (.var "resBase") (.var "helpBase"))).tensor
    (clr (.var "helpBase") (.var "addrBase"))).tensor
    (clr (.var "addrBase") (.var "ppBase"))).tensor
    (clr (.var "ppBase") (.var "top"))).tensor
    (zs (.var "top") (.var "cb"))).tensor
    (clr (.var "cb") (.add (.var "cb") (cwE (.var "P"))))).tensor
    (zs (.add (.var "cb") (cwE (.var "P"))) (.var "recBase"))).tensor
    (clr (.var "recBase") (.var "recTop"))).tensor
    (zs (.var "recTop") (.var "dim"))

/-- the `ensures` writer: the last dlog word, the accumulated residue modulo `trunc`, the lanes'
extra registers clean, every record unnamed -/
def pOutL : Writer :=
  ((coreL (.app "dlogAfter" [.var "P", .var "y"])
      (.mod (.add (.var "s") (.app "approxResidue" [.var "P", .var "y"])) (.var "trunc"))).tensor
    (zs (.add (.var "cb") (cwE (.var "P"))) (.var "recBase"))).tensor
    (zs (.var "recTop") (.var "dim"))

theorem pInL_basis : isBasisWriter pInL = true := rfl
theorem pOutL_basis : isBasisWriter pOutL = true := rfl

end FormalRV.Audit.Gidney2025Fixed.Lanes
