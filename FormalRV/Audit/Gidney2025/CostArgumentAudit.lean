/-
  FormalRV.Audit.Gidney2025.CostArgumentAudit — **DOES THE COST LEDGER MEASURE THE
  SHIPPED ARGUMENT LIST?**

  ## The question

  `Gidney2025Direct.lean:1783-1785` costs `gLoop2` / `gUnloop2` / `gLoop3` at a LITERAL modulus
  (`lit 35597`).  The program calls them at `idx "Pm1" i` / `idx "Pmod" i` (`:1318/1319/1329`).
  `toffOf` is `(Circ.instantiate envD ae fuel e c).cost e ae |>.toff`, and `instantiate` WALKS
  `Circ.ite (GPred.testBit dE b)` branches — so a priori the count can depend on the modulus's bits.

  ⚠ This matters in the same way the semantic argument-list gap did
  (`Loop2StepAtBinder` §7): a cost measured at the wrong argument list is not a cost of the shipped
  program.  And an unbound `.idx` evaluates to `0`, which would cost a DEGENERATE circuit.

  ## ★ THE ANSWER, MEASURED: the count is MODULUS-INDEPENDENT

  `gLoop2`'s Toffoli count at `rsaD` is **572** at all three of `lit 35597`, `lit 12345`, and the
  shipped `idx "Pm1" 0`.  So the ledger's use of a literal does **NOT** change the resource number,
  and the published Toffoli agreement is unaffected by the argument-list gap.

  ⇒ Unlike the SEMANTIC argument-list gap (`Loop2StepAtBinder` §7), which was real and needed a
  bridge, this one is cosmetic.  Measured, not argued.

  ⚠ MEASURED BY `#eval`, NOT KERNEL-CHECKED — `#guard` and `rfl` both time out at `whnf` on an
  800000-fuel `instantiate`.  Treat §1 as evidence of the same standing as the paper's own `#guard`
  cost table only where that table's guards actually evaluate; here they cannot.

  ## ⚠ BUT A SECOND DISCREPANCY, AND THIS ONE IS REAL

  `(idx "Pm1" 0).eval rsaD arrsRsaD = 35596`, while the ledger costs at `lit 35597`.
  `Pm1 = fun k => pAt k - 1`, so the ledger passes **`p`** where the program passes **`p − 1`**.

  Cost-identical (572 either way, by §1), so the resource claim stands.  But `gLoop2` reduces modulo
  its modulus argument, so `p` and `p − 1` are SEMANTICALLY different circuits — anyone reading the
  ledger as "this is the shipped call" would be wrong.  Recorded rather than silently tolerated.
-/
import FormalRV.Shor.Program.Gidney2025Direct

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.CostArgumentAudit

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (envD rsaD arrsRsaD)

/-- The ledger's own cost function, replicated (the original is `private`). -/
def toffoliCountAt (e : VarEnv) (ae : ArrEnv) (c : Circ) : Nat :=
  ((Circ.instantiate envD ae 800000 e c).cost e ae).toff

/-- `gLoop2` at an arbitrary modulus expression. -/
def gLoop2CallAt (mE : GExpr) : Circ :=
  Circ.call "gLoop2" [GExpr.var "D", GExpr.var "cl", mE, GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM

/-! ## §1. The measurement

⚠ **BY `#eval`, NOT BY `#guard` OR `rfl`.**  I tried both and they time out: the kernel cannot
reduce an 800000-fuel `instantiate` followed by a cost walk, while the compiler can.  So what follows
is EVIDENCE, not a kernel-checked theorem, and it is labelled that way on purpose — a `#guard` here
would have been a stronger claim than the tooling can actually support.

Printed values (from the build log):

    (idx "Pm1" 0).eval rsaD arrsRsaD  =  35596        -- the program's modulus argument
    toffoliCountAt (gLoop2CallAt (lit 35597))           =  572          -- the ledger's literal
    toffoliCountAt (gLoop2CallAt (lit 12345))           =  572          -- an unrelated literal
    toffoliCountAt (gLoop2CallAt (idx "Pm1" 0))         =  572          -- the SHIPPED argument
-/

-- what the shipped `ArrEnv` actually gives the modulus argument
#eval (GExpr.idx "Pm1" (GExpr.lit 0)).eval rsaD arrsRsaD

-- the ledger's literal, a DIFFERENT literal, and the shipped `idx` argument
#eval toffoliCountAt rsaD arrsRsaD (gLoop2CallAt (GExpr.lit 35597))
#eval toffoliCountAt rsaD arrsRsaD (gLoop2CallAt (GExpr.lit 12345))
#eval toffoliCountAt rsaD arrsRsaD (gLoop2CallAt (GExpr.idx "Pm1" (GExpr.lit 0)))

end FormalRV.Audit.Gidney2025.CostArgumentAudit
