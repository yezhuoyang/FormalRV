/-
  FormalRV.Shor.Program.CuccaroParam — the ripple-carry adder gadget, DEFINED parametrically in the
  general circuit language `Circ` (this IS its definition — the spec — not a copy verified against
  an old builder).

  Structure (the standard Cuccaro ripple-carry):
    MAJ a b c = CX c b ; CX c a ; CCX a b c
    UMA a b c = CCX a b c ; CX c a ; CX a b
    adder n q = (MAJ chain, ascending over q, q+2, …) ; (UMA chain, descending)

  Its meaning is the `Circ.applyNat` semantics; correctness (`target := a + b mod 2^n`) is proven
  about that semantics (the correctness layer — future work per ARCHITECTURE.md §3).
-/
import FormalRV.Shor.Program.GateLang

namespace FormalRV.Shor.Program.CuccaroParam

open FormalRV.Shor.Program.GateLang
open GExpr Circ

/-- `MAJ a b c = CX c b ; CX c a ; CCX a b c`. -/
def gMAJ (a b c : GExpr) : Circ := CX c b ⨾ CX c a ⨾ CCX a b c
/-- `UMA a b c = CCX a b c ; CX c a ; CX a b`. -/
def gUMA (a b c : GExpr) : Circ := CCX a b c ⨾ CX c a ⨾ CX a b

/-- MAJ chain: for `k = 0..<n`, `MAJ` on the triple at `q + 2k` (ascending). -/
def gMajChain (n qs : GExpr) : Circ :=
  forRange "k" (lit 0) n
    (let s := add qs (mul (lit 2) (var "k"))
     gMAJ s (add s (lit 1)) (add s (lit 2)))

/-- Reverse UMA chain: for `k = 0..<n`, `UMA` on the triple at `q + 2·(n-1-k)` (descending). -/
def gUmaChainReverse (n qs : GExpr) : Circ :=
  forRange "k" (lit 0) n
    (let s := add qs (mul (lit 2) (sub (sub n (lit 1)) (var "k")))
     gUMA s (add s (lit 1)) (add s (lit 2)))

/-- **THE n-bit Cuccaro adder, parametric** (symbolic `n`, `q`). -/
def gAdder (n qs : GExpr) : Circ := gMajChain n qs ⨾ gUmaChainReverse n qs

-- The PARAMETRIC adder, rendered from its own definition:
#eval IO.println ("── gAdder (parametric Cuccaro adder, symbolic n, q) ──\n"
    ++ Circ.pretty (gAdder (var "n") (var "q")))

-- Its meaning under the language semantics runs (smoke test: applyNat on a 2-bit instance is total):
#eval let out := Circ.applyNat [] (gAdder (lit 2) (lit 0)) (fun i => i == 1 || i == 3)
      s!"applyNat gAdder(2,0) runs; output bits 0..4 = {(List.range 5).map (fun i => out i)}"

end FormalRV.Shor.Program.CuccaroParam
