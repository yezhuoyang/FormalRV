/-
  FormalRV.Shor.Program.Gadgets — THE gadget library: every Shor arithmetic gadget, named,
  parameterized, and DEFINED exactly once.

  A program calls gadgets (`cAddModN(bits=…, q=…, N=…, c=…, ctrl=…, flag=…)`) so it stays readable,
  and `Circ.expand shorGadgets fuel` inlines the calls down to X/CX/CCX — the readable program and
  the elementary circuit are the same object by construction.

  Layering (each gadget defined in terms of the ones above it):
      MAJ, UMA, MAJinv                elementary Cuccaro cells
      majChain, umaChainRev, majChainInv
      adder                           = majChain ; umaChainRev
      prepConst, prepMasked           constant reads (branch on the bits of the constant)
      addConst, condAdd, condSub      add-constant family
      compareConst, ctrlCompare       comparisons vs a constant
      cAddModN                        controlled modular add-constant (the mod-reduction core)
      qubitSwap, swapAccMult, revRegSwap, encodeAdapter
      modMulConst, modMulInPlace, modMulMCP     the modular multiplier

  Positions: gadgets take explicit position parameters (`q`, `flag`, `ctrl`, `off`) rather than a
  post-hoc index shift — `off + idx` is exactly what the repo's `Gate.shift off` computes, but
  expressed parametrically, which is what a symbolic language wants.

  Binder convention (capture-avoidance): gadget bodies bind only `k`,`b`,`w`,`s`,`r`; no gadget
  PARAMETER uses those names, and callers bind `j` — so no argument is ever captured.
-/
import FormalRV.Shor.Program.GateLang

namespace FormalRV.Shor.Program.Gadgets

open FormalRV.Shor.Program.GateLang
open GExpr Circ

/-! ## Helpers to keep the definitions readable -/

private def v (s : String) : GExpr := var s
private def n0 : GExpr := lit 0
private def n1 : GExpr := lit 1
private def n2 : GExpr := lit 2
/-- Call gadget `nm` with `args`. -/
private def gcall (nm : String) (args : List GExpr) : Circ := Circ.call nm args

/-- `mult_control_idx bits j = 2 + (2·bits + 1) + j`, offset by `off`. -/
private def ctrlIdx (off bits j : GExpr) : GExpr :=
  add off (add (add n2 (add (mul n2 bits) n1)) j)
/-- `modmult_target_idx i = 2 + 2·i + 1`, offset by `off`. -/
private def targIdx (off i : GExpr) : GExpr := add off (add (add n2 (mul n2 i)) n1)

/-! ## The library -/

/-- The complete Shor gadget library. Order matters only for readability. -/
def shorGadgets : GadgetEnv :=
  [ -- ── elementary Cuccaro cells ──
    { name := "MAJ", params := ["a","b","c"], doc := "majority: CX c b ; CX c a ; CCX a b c",
      body := CX (v "c") (v "b") ⨾ CX (v "c") (v "a") ⨾ CCX (v "a") (v "b") (v "c") }
  , { name := "UMA", params := ["a","b","c"], doc := "unmajority-and-add: CCX a b c ; CX c a ; CX a b",
      body := CCX (v "a") (v "b") (v "c") ⨾ CX (v "c") (v "a") ⨾ CX (v "a") (v "b") }
  , { name := "MAJinv", params := ["a","b","c"], doc := "inverse majority: CCX a b c ; CX c a ; CX c b",
      body := CCX (v "a") (v "b") (v "c") ⨾ CX (v "c") (v "a") ⨾ CX (v "c") (v "b") }

    -- ── ripple chains ──
  , { name := "majChain", params := ["n","q"], doc := "MAJ on the triple at q+2k, ascending",
      body := forRange "k" n0 (v "n")
                (gcall "MAJ" [ add (v "q") (mul n2 (v "k"))
                             , add (add (v "q") (mul n2 (v "k"))) n1
                             , add (add (v "q") (mul n2 (v "k"))) n2 ]) }
  , { name := "majChainInv", params := ["n","q"], doc := "MAJinv on the triple at q+2(n-1-k), descending",
      body := forRange "k" n0 (v "n")
                (gcall "MAJinv" [ add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))
                                , add (add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))) n1
                                , add (add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))) n2 ]) }
  , { name := "umaChainRev", params := ["n","q"], doc := "UMA on the triple at q+2(n-1-k), descending",
      body := forRange "k" n0 (v "n")
                (gcall "UMA" [ add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))
                             , add (add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))) n1
                             , add (add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))) n2 ]) }

    -- ── THE adder ──
  , { name := "adder", params := ["n","q"], doc := "n-bit Cuccaro ripple-carry adder at q",
      body := gcall "majChain" [v "n", v "q"] ⨾ gcall "umaChainRev" [v "n", v "q"] }

    -- ── constant reads ──
  , { name := "prepConst", params := ["bits","q","c"], doc := "write constant c into the read register",
      body := forRange "b" n0 (v "bits")
                (ite (GPred.testBit (v "c") (v "b"))
                  (X (add (add (v "q") (mul n2 (v "b"))) n2)) skip) }
  , { name := "prepMasked", params := ["bits","q","c","flag"], doc := "write c, masked by flag",
      body := forRange "b" n0 (v "bits")
                (ite (GPred.testBit (v "c") (v "b"))
                  (CX (v "flag") (add (add (v "q") (mul n2 (v "b"))) n2)) skip) }

    -- ── add-constant family ──
  , { name := "addConst", params := ["bits","q","c"], doc := "target += c  (mod 2^bits)",
      body := gcall "prepConst" [v "bits", v "q", v "c"] ⨾ gcall "adder" [v "bits", v "q"]
                ⨾ gcall "prepConst" [v "bits", v "q", v "c"] }
  , { name := "condAdd", params := ["bits","q","c","flag"], doc := "target += c iff flag",
      body := gcall "prepMasked" [v "bits", v "q", v "c", v "flag"] ⨾ gcall "adder" [v "bits", v "q"]
                ⨾ gcall "prepMasked" [v "bits", v "q", v "c", v "flag"] }
  , { name := "condSub", params := ["bits","q","N","flag"], doc := "target -= N iff flag (two's complement)",
      body := gcall "condAdd" [v "bits", v "q", sub (pow n2 (v "bits")) (v "N"), v "flag"] }

    -- ── comparisons ──
  , { name := "compareConst", params := ["bits","q","N","flag"], doc := "flag ^= carry(target + 2^bits - N)",
      body := gcall "prepConst" [v "bits", v "q", sub (pow n2 (v "bits")) (v "N")]
                ⨾ gcall "majChain" [v "bits", v "q"]
                ⨾ CX (add (v "q") (mul n2 (v "bits"))) (v "flag")
                ⨾ gcall "majChainInv" [v "bits", v "q"]
                ⨾ gcall "prepConst" [v "bits", v "q", sub (pow n2 (v "bits")) (v "N")] }
  , { name := "ctrlCompare", params := ["bits","q","c","ctrl","flag"], doc := "compareConst, masked by ctrl",
      body := gcall "prepMasked" [v "bits", v "q", sub (pow n2 (v "bits")) (v "c"), v "ctrl"]
                ⨾ gcall "majChain" [v "bits", v "q"]
                ⨾ CX (add (v "q") (mul n2 (v "bits"))) (v "flag")
                ⨾ gcall "majChainInv" [v "bits", v "q"]
                ⨾ gcall "prepMasked" [v "bits", v "q", sub (pow n2 (v "bits")) (v "c"), v "ctrl"] }

    -- ── the mod-reduction core ──
  , { name := "cAddModN", params := ["bits","q","N","c","ctrl","flag"],
      doc := "controlled modular add-constant: target += c mod N iff ctrl",
      body := ite (GPred.isZero (v "c")) skip
                ( gcall "condAdd"      [v "bits", v "q", v "c", v "ctrl"]
                  ⨾ gcall "compareConst" [v "bits", v "q", v "N", v "flag"]
                  ⨾ gcall "condSub"      [v "bits", v "q", v "N", v "flag"]
                  ⨾ gcall "ctrlCompare"  [v "bits", v "q", v "c", v "ctrl", v "flag"]
                  ⨾ CX (v "ctrl") (v "flag") ) }

    -- ── swaps ──
  , { name := "qubitSwap", params := ["a","b"], doc := "SWAP via three CNOTs",
      body := CX (v "a") (v "b") ⨾ CX (v "b") (v "a") ⨾ CX (v "a") (v "b") }
  , { name := "swapAccMult", params := ["off","bits"], doc := "swap accumulator ↔ multiplier register",
      body := forRange "s" n0 (v "bits")
                (gcall "qubitSwap" [ targIdx (v "off") (v "s"), ctrlIdx (v "off") (v "bits") (v "s") ]) }
  , { name := "revRegSwap", params := ["n","oA","oB"], doc := "reverse-pairing register swap",
      body := forRange "r" n0 (v "n")
                (gcall "qubitSwap" [ add (v "oA") (v "r")
                                   , add (v "oB") (sub (sub (v "n") n1) (v "r")) ]) }
  , { name := "encodeAdapter", params := ["off","bits"], doc := "data register ↔ multiplier register layout",
      body := gcall "revRegSwap" [ v "bits", v "off", ctrlIdx (add (v "off") (v "bits")) (v "bits") n0 ] }

    -- ── THE modular multiplier ──
  , { name := "modMulConst", params := ["off","bits","N","a"],
      doc := "accumulator += a·x mod N  (shift-and-add over the multiplier bits)",
      body := forRange "w" n0 (v "bits")
                (gcall "cAddModN"
                  [ v "bits", add (v "off") n2, v "N"
                  , mod (mul (v "a") (pow n2 (v "w"))) (v "N")
                  , ctrlIdx (v "off") (v "bits") (v "w")
                  , add (v "off") n1 ]) }
  , { name := "modMulInPlace", params := ["off","bits","N","a","ainv"],
      doc := "x ↦ a·x mod N in place: compute ; swap ; uncompute",
      body := gcall "modMulConst" [v "off", v "bits", v "N", v "a"]
                ⨾ gcall "swapAccMult" [v "off", v "bits"]
                ⨾ gcall "modMulConst" [v "off", v "bits", v "N", mod (sub (v "N") (v "ainv")) (v "N")] }
  , { name := "modMulMCP", params := ["off","bits","N","a","ainv"],
      doc := "THE modular multiplier at the MCP layout: encode ; in-place ; encode",
      body := gcall "encodeAdapter" [v "off", v "bits"]
                ⨾ gcall "modMulInPlace" [add (v "off") (v "bits"), v "bits", v "N", v "a", v "ainv"]
                ⨾ gcall "encodeAdapter" [v "off", v "bits"] }
  ]

end FormalRV.Shor.Program.Gadgets
