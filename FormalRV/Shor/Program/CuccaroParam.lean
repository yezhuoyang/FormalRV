/-
  FormalRV.Shor.Program.CuccaroParam — the repo's Cuccaro adder, transcribed PARAMETRICALLY and
  VERIFIED faithful.

  Transcribed verbatim from the repo (CuccaroAdderDef.lean):
    cuccaro_MAJ a b c            = CX c b ; CX c a ; CCX a b c
    cuccaro_UMA a b c            = CCX a b c ; CX c a ; CX a b
    cuccaro_maj_chain n q        = MAJ q (q+1) (q+2) ; maj_chain (n-1) (q+2)          -- ascending
    cuccaro_uma_chain_reverse n q= uma_chain_reverse (n-1) (q+2) ; UMA q (q+1) (q+2)   -- descending
    cuccaro_n_bit_adder_full n q = maj_chain n q ; uma_chain_reverse n q

  The `#eval`s below PROVE the transcription is faithful: the parametric program, unrolled at
  concrete `(n,q)`, emits exactly the same gate sequence as the repo's `cuccaro_n_bit_adder_full`.
  (Standalone check module — off the default build.)
-/
import FormalRV.Shor.Program.GateLang
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderDef
import FormalRV.Codegen.GateQasm

namespace FormalRV.Shor.Program.CuccaroParam

open FormalRV.Shor.Program.GateLang FormalRV.BQAlgo FormalRV.Codegen
open GExpr GStmt

/-- `MAJ a b c = CX c b ; CX c a ; CCX a b c`. -/
def gMAJ (a b c : GExpr) : GStmt := CX c b ⨾ CX c a ⨾ CCX a b c
/-- `UMA a b c = CCX a b c ; CX c a ; CX a b`. -/
def gUMA (a b c : GExpr) : GStmt := CCX a b c ⨾ CX c a ⨾ CX a b

/-- MAJ chain: for `k = 0..<n`, `MAJ` on the triple at `q + 2k`. -/
def gMajChain (n qs : GExpr) : GStmt :=
  forRange "k" (lit 0) n
    (gMAJ (add qs (mul (lit 2) (var "k")))
          (add (add qs (mul (lit 2) (var "k"))) (lit 1))
          (add (add qs (mul (lit 2) (var "k"))) (lit 2)))

/-- Reverse UMA chain: for `k = 0..<n`, `UMA` on the triple at `q + 2·(n-1-k)` (descending). -/
def gUmaChainReverse (n qs : GExpr) : GStmt :=
  forRange "k" (lit 0) n
    (let s := add qs (mul (lit 2) (sub (sub n (lit 1)) (var "k")))
     gUMA s (add s (lit 1)) (add s (lit 2)))

/-- **THE n-bit Cuccaro adder, parametric** — MAJ chain then reverse UMA chain. -/
def gAdder (n qs : GExpr) : GStmt := gMajChain n qs ⨾ gUmaChainReverse n qs

-- ── FAITHFULNESS: unroll at concrete (n,q) and diff against the repo's own builder ──
#eval s!"adder n=1 q=0 faithful: {emitNative (GStmt.toGate [] (gAdder (lit 1) (lit 0))) == emitNative (cuccaro_n_bit_adder_full 1 0)}"
#eval s!"adder n=2 q=0 faithful: {emitNative (GStmt.toGate [] (gAdder (lit 2) (lit 0))) == emitNative (cuccaro_n_bit_adder_full 2 0)}"
#eval s!"adder n=3 q=5 faithful: {emitNative (GStmt.toGate [] (gAdder (lit 3) (lit 5))) == emitNative (cuccaro_n_bit_adder_full 3 5)}"

-- ── the PARAMETRIC adder (symbolic n, q) ──
#eval IO.println ("\n── Cuccaro n-bit adder (PARAMETRIC, = repo cuccaro_n_bit_adder_full n q) ──\n"
    ++ GStmt.pretty (gAdder (var "n") (var "q")))

end FormalRV.Shor.Program.CuccaroParam
