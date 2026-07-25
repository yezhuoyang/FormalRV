/-
  FormalRV.Shor.Program.GidneyPrograms — the GE2021 and Gidney-2025 programs in the MINIMAL
  language (`GateLang`), with simple fast tests.

  The point of this file is to show that the minimal core is enough: **everything in both
  papers is an ordinary circuit.**  There is no `prim` and no paper-specific primitive.  In
  particular the five things that used to be opaque are now gadgets built from X/CX/CCX/H/Rz
  plus measurement and classical feedback:

      npar_H        -> a loop of H
      QFTinv        -> `scIQFT`: H + classically-controlled Rz, driven by measured bits
      measure_phase -> a loop of `measure`
      phaseup       -> an AND ladder with CZ leaves (CZ = ctrl + Rz)
      cosetPrep     -> H on the runway band + a controlled modular add

  `mz` (measure-and-reset) is likewise no longer primitive: it is
  `measure q c ; cif c (X q)` — which is also what Gidney's measured uncompute physically does.
-/
import FormalRV.Shor.Program.GateLang

namespace FormalRV.Shor.Program.GidneyPrograms

open FormalRV.Shor.Program.GateLang
open GExpr Circ

/-! ## §1. Harness + shorthands -/

def chk (name : String) (ok : Bool) : String :=
  (if ok then "  PASS  " else "  ****FAIL****  ") ++ name

/-- BUILD-FAILING form of `chk`, for use with `#guard` (`#eval chk …` prints "FAIL" but still
    builds green, so a broken check would never be noticed).  On failure this prints `chk`'s
    report and then returns `false`, which makes `#guard` a build error carrying that report. -/
def chk! (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace chk name ok; false

def fuel : Nat := 400

/-- Instantiate a parametric program at a concrete environment. -/
def inst (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (c : Circ) : Circ :=
  Circ.instantiate genv aenv fuel env c

private def v (s : String) : GExpr := var s
private def n0 : GExpr := lit 0
private def n1 : GExpr := lit 1
private def n2 : GExpr := lit 2
private def n3 : GExpr := lit 3
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args
/-- `bit b of c` — the language's parameter predicate (unfolds to `Nat.testBit`). -/
private def bitOf (c b : GExpr) : GPred := GPred.testBit c b
/-- `e ≠ 0` — the generic compile-time branch. -/
private def nz (e : GExpr) : GPred := GPred.nonzero e

/-! ## §2. THE GADGET LIBRARY

Wire conventions follow the repo: the Gidney adder at base 0 has read `3i`, target `3i+1`,
carry `3i+2`.  `cb` is the base index of the CLASSICAL bit register a gadget may use. -/

def gidneyGadgets : GadgetEnv :=
  [ -- ═══ plumbing ═══
    { name := "cxCascade", params := ["n","cStride","cBase","tStride","tBase"]
    , doc := "CX from a source register to a target register, arbitrary strides"
    , body := forRange "i" n0 (v "n")
                (CX (add (v "cBase") (mul (v "cStride") (v "i")))
                    (add (v "tBase") (mul (v "tStride") (v "i")))) }

  , { name := "copyWindowTo", params := ["w","yBase","j","addrBase"]
    , doc := "copy exponent window j into the lookup address register"
    , body := forRange "i" n0 (v "w")
                (CX (add (add (v "yBase") (mul (v "j") (v "w"))) (v "i"))
                    (add (v "addrBase") (v "i"))) }

  , { name := "hadamards", params := ["base","n"]
    , doc := "npar_H — was a `prim`, is a loop of H"
    , body := forRange "i" n0 (v "n") (H (add (v "base") (v "i"))) }

  , { name := "measureAll", params := ["base","n","cb"]
    , doc := "measure_phase — was a `prim`, is a loop of `measure`"
    , body := forRange "i" n0 (v "n")
                (measure (add (v "base") (v "i")) (add (v "cb") (v "i"))) }

    -- ═══ Gidney logical-AND ripple adder ═══
  , { name := "gidneyFirst", params := []
    , body := (CCX (lit 0) (lit 1) (lit 2) ⨾ CX (lit 2) (lit 3)) ⨾ CX (lit 2) (lit 4) }

  , { name := "gidneyInterior", params := ["i"]
    , body := ((CCX (mul n3 (v "i")) (add (mul n3 (v "i")) n1) (add (mul n3 (v "i")) n2)
                ⨾ CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2))
                ⨾ CX (add (mul n3 (v "i")) n2) (mul n3 (add (v "i") n1)))
                ⨾ CX (add (mul n3 (v "i")) n2) (add (mul n3 (add (v "i") n1)) n1) }

  , { name := "gidneyLast", params := ["i"]
    , body := CCX (mul n3 (v "i")) (add (mul n3 (v "i")) n1) (add (mul n3 (v "i")) n2)
                ⨾ CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2) }

  , { name := "gidneyForwardProp", params := ["m"]
    , body := forRange "i" n0 (v "m")
                (ite (nz (v "i")) (gc "gidneyInterior" [v "i"]) (gc "gidneyFirst" [])) }

  , { name := "gidneyForward", params := ["n"]
    , doc := "forward carry sweep of an n-bit Gidney adder (n Toffoli)"
    , body := gc "gidneyForwardProp" [sub (v "n") n1] ⨾ gc "gidneyLast" [sub (v "n") n1] }

  , { name := "finalCxCascade", params := ["n"]
    , body := forRange "i" n0 (v "n") (CX (mul n3 (v "i")) (add (mul n3 (v "i")) n1)) }

    -- The measured carry release.  `mz` is DERIVED (measure ; cif ; X) — which is exactly what
    -- Gidney's measured uncompute physically is: measure, then a Clifford fixup on the outcome.
  , { name := "gidneyMeasLastRev", params := ["i","cb"]
    , body := CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2)
                ⨾ Circ.mz (add (mul n3 (v "i")) n2) (add (v "cb") (v "i")) }

  , { name := "gidneyMeasInteriorRev", params := ["i","cb"]
    , body := CX (add (mul n3 (v "i")) n2) (add (mul n3 (add (v "i") n1)) n1)
                ⨾ CX (add (mul n3 (v "i")) n2) (mul n3 (add (v "i") n1))
                ⨾ CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2)
                ⨾ Circ.mz (add (mul n3 (v "i")) n2) (add (v "cb") (v "i")) }

  , { name := "gidneyMeasFirstRev", params := ["cb"]
    , body := CX n2 (lit 4) ⨾ CX n2 n3 ⨾ Circ.mz n2 (v "cb") }

  , { name := "gidneyMeasReverse", params := ["n","cb"]
    , doc := "Last(n-1) ; Interior(n-2..1) descending ; First — Toffoli-free"
    , body := gc "gidneyMeasLastRev" [sub (v "n") n1, v "cb"]
                ⨾ forRange "k" n0 (sub (v "n") n2)
                    (gc "gidneyMeasInteriorRev" [sub (sub (v "n") n2) (v "k"), v "cb"])
                ⨾ gc "gidneyMeasFirstRev" [v "cb"] }

  , { name := "gidneyAddMeasured", params := ["n","cb"]
    , doc := "THE measured Gidney adder: forward ; finalCx ; measured reverse (n Toffoli)"
    , body := gc "gidneyForward" [v "n"] ⨾ gc "finalCxCascade" [v "n"]
                ⨾ gc "gidneyMeasReverse" [v "n", v "cb"] }

    -- ═══ Babbush unary-iteration QROM — recursive, but still just a circuit ═══
  , { name := "unaryQROM", params := ["d","W","addrBase","ancBase","posBase","posStride","ctrl","base","tOff","cb"]
    , doc := "unary-iteration QROM read; 2^d - 1 Toffoli.  The TABLE is an array parameter."
    , body :=
        ite (nz (v "d"))
          -- node: split on address bit d-1
          ( CCX (v "ctrl") (add (v "addrBase") (sub (v "d") n1))
                (add (v "ancBase") (sub (v "d") n1))
            ⨾ gc "unaryQROM"
                [ sub (v "d") n1, v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , add (v "ancBase") (sub (v "d") n1)
                , add (v "base") (pow n2 (sub (v "d") n1)), v "tOff", v "cb" ]
            ⨾ CX (v "ctrl") (add (v "ancBase") (sub (v "d") n1))
            ⨾ gc "unaryQROM"
                [ sub (v "d") n1, v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , add (v "ancBase") (sub (v "d") n1), v "base", v "tOff", v "cb" ]
            ⨾ CX (v "ctrl") (add (v "ancBase") (sub (v "d") n1))
            ⨾ Circ.mz (add (v "ancBase") (sub (v "d") n1))
                      (add (v "cb") (sub (v "d") n1)) )
          -- leaf: emit the word CNOTs for the covered constant `base`.
          -- DESCENDING j: the repo's `cx_gates_from_indices` is
          -- `tgt :: xs => seq (recurse xs) (CX ctrl tgt)`, which emits the index list back to
          -- front.  These CNOTs share a control and hit distinct targets so they commute, but
          -- syntactic identity with the repo term requires matching the order.
          ( forRange "j" n0 (v "W")
              (ite (bitOf (idx "T" (add (v "tOff") (v "base"))) (sub (sub (v "W") n1) (v "j")))
                (CX (v "ctrl")
                    (add (v "posBase")
                         (mul (v "posStride") (sub (sub (v "W") n1) (v "j"))))) skip) ) }

    -- ═══ the semi-classical inverse QFT — was `prim "QFTinv"` ═══
    -- This is the REAL thing: measure each wire, then feed the outcome forward as a classical
    -- control on the remaining rotations.  Only expressible because `measure`/`cif` exist.
  , { name := "scStage", params := ["base","w","k","cb"]
    , doc := "classically-controlled phase rungs into base+k, then H, then measure"
    , body := forRange "j" (add (v "k") n1) (v "w")
                (Circ.cphaseC (add (v "cb") (v "j")) (add (v "base") (v "k")) (sub (v "j") (v "k")))
                ⨾ H (add (v "base") (v "k"))
                ⨾ measure (add (v "base") (v "k")) (add (v "cb") (v "k")) }

  , { name := "scIQFT", params := ["base","w","cb"]
    , doc := "semi-classical inverse QFT on [base, base+w): stages k = w-1 .. 0"
    , body := forRange "t" n0 (v "w")
                (gc "scStage" [v "base", v "w", sub (sub (v "w") n1) (v "t"), v "cb"]) }

    -- The Berry split phaseup -- was `prim "phaseup"`, now a transcription of the repo's
    -- `splitPhaseLookupSkeleton` = oneHotRead ; phaseWalkSkeleton ; oneHotRead.
    -- Frame: ctrl = 0, address bit i at 1+2i, AND-ancilla i at 2i+2.
  , { name := "enterSeg", params := ["i","parent"]
    , doc := "X(addr i) ; CCX(parent, addr i, and i) ; X(addr i)"
    , body := X (add n1 (mul n2 (v "i")))
                ⨾ CCX (v "parent") (add n1 (mul n2 (v "i"))) (add (mul n2 (v "i")) n2)
                ⨾ X (add n1 (mul n2 (v "i"))) }

  , { name := "grayWalkOneHot", params := ["d","i","parent","vPrefix","w1","w2","base"]
    , doc := "grayWalk with the one-hot table 2^(vPrefix / 2^w2), writing into base + h"
    , body :=
        ite (nz (v "d"))
          ( gc "enterSeg" [v "i", v "parent"]
            ⨾ gc "grayWalkOneHot"
                  [ sub (v "d") n1, add (v "i") n1, add (mul n2 (v "i")) n2
                  , v "vPrefix", v "w1", v "w2", v "base" ]
            ⨾ CX (v "parent") (add (mul n2 (v "i")) n2)
            ⨾ gc "grayWalkOneHot"
                  [ sub (v "d") n1, add (v "i") n1, add (mul n2 (v "i")) n2
                  , add (v "vPrefix") (pow n2 (v "i")), v "w1", v "w2", v "base" ]
            ⨾ CCX (v "parent") (add n1 (mul n2 (v "i"))) (add (mul n2 (v "i")) n2) )
          ( gc "wordCnotsRev"
              [ pow n2 (v "w1"), v "base", n1, v "parent"
              , pow n2 (div (v "vPrefix") (pow n2 (v "w2"))) ] ) }

  , { name := "oneHotRead", params := ["w1","w2","base"]
    , body := gc "grayWalkOneHot" [v "w1", v "w2", n0, n0, v "w1", v "w2", v "base"] }

  , { name := "phaseWalkSkel", params := ["d","i","parent"]
    , doc := "the CZ-leaf phase walk skeleton (its CZ leaves are Clifford, so T-free)"
    , body :=
        ite (nz (v "d"))
          ( gc "enterSeg" [v "i", v "parent"]
            ⨾ gc "phaseWalkSkel" [sub (v "d") n1, add (v "i") n1, add (mul n2 (v "i")) n2]
            ⨾ CX (v "parent") (add (mul n2 (v "i")) n2)
            ⨾ gc "phaseWalkSkel" [sub (v "d") n1, add (v "i") n1, add (mul n2 (v "i")) n2]
            ⨾ CCX (v "parent") (add n1 (mul n2 (v "i"))) (add (mul n2 (v "i")) n2) )
          skip }

  , { name := "phaseup", params := ["w1","w2","base"]
    , doc := "splitPhaseLookupSkeleton: one-hot the hi half, phase-walk the lo half, un-one-hot"
    , body := gc "oneHotRead" [v "w1", v "w2", v "base"]
                ⨾ gc "phaseWalkSkel" [v "w2", n0, n0]
                ⨾ gc "oneHotRead" [v "w1", v "w2", v "base"] }

    -- ═══ coset representation prep — was `prim "cosetPrep"` ═══
  , { name := "cosetPrep", params := ["base","cm","N","flag"]
    , doc := "Hadamards on the runway band, then a controlled modular offset load"
    , body := gc "hadamards" [v "base", v "cm"]
                ⨾ forRange "i" n0 (v "cm")
                    (ctrl (add (v "base") (v "i"))
                      (forRange "b" n0 (v "cm")
                        (ite (bitOf (v "N") (v "b")) (X (add (v "flag") (v "b"))) skip))) }

    -- ═══ windowed multiplication (GE2021) ═══
  , { name := "lookupAdd", params := ["w","W","addrBase","ancBase","q","posStride","cb"]
    , body := gc "unaryQROM" [v "w", v "W", v "addrBase", v "ancBase", v "q", v "posStride", n0, n0, n0, v "cb"]
                ⨾ gc "gidneyAddMeasured" [v "W", v "cb"]
                ⨾ gc "unaryQROM" [v "w", v "W", v "addrBase", v "ancBase", v "q", v "posStride", n0, n0, n0, v "cb"] }

  , { name := "ehWindowStepAdHoc", params := ["wM","W","yBase","addrBase","ancBase","q","j","cb"]
    , body := gc "copyWindowTo" [v "wM", v "yBase", v "j", v "addrBase"]
                ⨾ gc "lookupAdd" [v "wM", v "W", v "addrBase", v "ancBase", v "q", n1, v "cb"]
                ⨾ gc "copyWindowTo" [v "wM", v "yBase", v "j", v "addrBase"] }

  , { name := "ehWindowPassAdHoc", params := ["wM","W","yBase","addrBase","ancBase","q","numWin","cb"]
    , body := forRange "j" n0 (v "numWin")
                (gc "ehWindowStepAdHoc"
                  [v "wM", v "W", v "yBase", v "addrBase", v "ancBase", v "q", v "j", v "cb"]) }

  , { name := "accYSwap", params := ["bits","accBase","yBase"]
    , body := gc "cxCascade" [v "bits", n3, add (v "accBase") n1, n1, v "yBase"]
                ⨾ gc "cxCascade" [v "bits", n1, v "yBase", n3, add (v "accBase") n1]
                ⨾ gc "cxCascade" [v "bits", n3, add (v "accBase") n1, n1, v "yBase"] }

  , { name := "ehWindowRound", params := ["wM","W","yBase","addrBase","ancBase","q","numWin","cb"]
    , doc := "one in-place windowed mul round: compute ; swap ; uncompute"
    , body := gc "ehWindowPassAdHoc"
                [v "wM", v "W", v "yBase", v "addrBase", v "ancBase", v "q", v "numWin", v "cb"]
                ⨾ gc "accYSwap" [v "W", v "q", v "yBase"]
                ⨾ gc "ehWindowPassAdHoc"
                    [v "wM", v "W", v "yBase", v "addrBase", v "ancBase", v "q", v "numWin", v "cb"] }

    -- ═══ Gidney 2025 ═══
    -- Cuccaro adder (the repo's other adder; GE2021's Bennett lookup-add uses it)
  , { name := "cuccaroMAJ", params := ["a","b","c"]
    , doc := "MAJ a b c = CX c b ; CX c a ; CCX a b c"
    , body := CX (v "c") (v "b") ⨾ CX (v "c") (v "a") ⨾ CCX (v "a") (v "b") (v "c") }

  , { name := "cuccaroUMA", params := ["a","b","c"]
    , doc := "UMA a b c = CCX a b c ; CX c a ; CX a b"
    , body := CCX (v "a") (v "b") (v "c") ⨾ CX (v "c") (v "a") ⨾ CX (v "a") (v "b") }

  , { name := "cuccaroMajChain", params := ["n","q"]
    , doc := "MAJ on the triple at q+2k, ascending"
    , body := forRange "k" n0 (v "n")
                (gc "cuccaroMAJ" [ add (v "q") (mul n2 (v "k"))
                                 , add (add (v "q") (mul n2 (v "k"))) n1
                                 , add (add (v "q") (mul n2 (v "k"))) n2 ]) }

  , { name := "cuccaroUmaChainRev", params := ["n","q"]
    , doc := "UMA on the triple at q+2(n-1-k), DESCENDING (the repo recurses tail-first)"
    , body := forRange "k" n0 (v "n")
                (gc "cuccaroUMA"
                  [ add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))
                  , add (add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))) n1
                  , add (add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))) n2 ]) }

  , { name := "cuccaroAdder", params := ["n","q"]
    , doc := "the n-bit Cuccaro adder: forward MAJ chain, then reverse UMA chain"
    , body := gc "cuccaroMajChain" [v "n", v "q"] ⨾ gc "cuccaroUmaChainRev" [v "n", v "q"] }

    -- The RELOCATED Cuccaro adder: contiguous accumulator + contiguous addend.
    -- The repo obtains this by RELABELLING the interleaved adder through a permutation sigma
    -- (`relocate accBase addBase n`).  Written here directly in the target layout, which is
    -- what sigma computes: accumulator at accBase+k, addend at addBase+k, carry-in addBase+n.
    --   sigma(accBase)      = addBase + n
    --   sigma(accBase+2k)   = addBase + k - 1   (k >= 1)
    --   sigma(accBase+2k+1) = accBase + k
    --   sigma(accBase+2k+2) = addBase + k
  , { name := "relocMajChain", params := ["n","accBase","addBase"]
    , body := forRange "k" n0 (v "n")
                (ite (nz (v "k"))
                  (gc "cuccaroMAJ" [ add (v "addBase") (sub (v "k") n1)
                                   , add (v "accBase") (v "k")
                                   , add (v "addBase") (v "k") ])
                  (gc "cuccaroMAJ" [ add (v "addBase") (v "n"), v "accBase", v "addBase" ])) }

  , { name := "relocUmaChainRev", params := ["n","accBase","addBase"]
    , body := forRange "k" n0 (v "n")
                (ite (nz (sub (sub (v "n") n1) (v "k")))
                  (gc "cuccaroUMA"
                    [ add (v "addBase") (sub (sub (sub (v "n") n1) (v "k")) n1)
                    , add (v "accBase") (sub (sub (v "n") n1) (v "k"))
                    , add (v "addBase") (sub (sub (v "n") n1) (v "k")) ])
                  (gc "cuccaroUMA" [ add (v "addBase") (v "n"), v "accBase", v "addBase" ])) }

  , { name := "relocAdder", params := ["n","accBase","addBase"]
    , doc := "relocatedAdderCircuit: Cuccaro on a contiguous accumulator + contiguous addend"
    , body := gc "relocMajChain" [v "n", v "accBase", v "addBase"]
                ⨾ gc "relocUmaChainRev" [v "n", v "accBase", v "addBase"] }

    -- measured constant / conditional adds (Gidney 2025 loop2 + loop4)
  , { name := "loadConst", params := ["W","d"]
    , doc := "unconditional X on the read positions where d has a bit set"
    , body := forRange "b" n0 (v "W")
                (ite (bitOf (v "d") (v "b")) (X (mul n3 (v "b"))) skip) }

  , { name := "prepMaskedP", params := ["W","p","flag"]
    , doc := "CX from the flag onto the read positions where p has a bit set"
    , body := forRange "b" n0 (v "W")
                (ite (bitOf (v "p") (v "b")) (CX (v "flag") (mul n3 (v "b"))) skip) }

  , { name := "addConstMeasured", params := ["W","d","cb"]
    , doc := "target += d mod 2^W: load ; measured adder ; unload"
    , body := gc "loadConst" [v "W", v "d"] ⨾ gc "gidneyAddMeasured" [v "W", v "cb"]
                ⨾ gc "loadConst" [v "W", v "d"] }

  , { name := "conditionalAddP", params := ["W","flag","p","cb"]
    , doc := "target += (flag ? p : 0): masked load ; measured adder ; unload"
    , body := gc "prepMaskedP" [v "W", v "p", v "flag"] ⨾ gc "gidneyAddMeasured" [v "W", v "cb"]
                ⨾ gc "prepMaskedP" [v "W", v "p", v "flag"] }

  , { name := "gidneyModAddFixup", params := ["bits","p","c","cb"]
    , doc := "subtract (p-c) ; copy underflow to the flag ; conditional +p ; release the flag"
    , body := gc "addConstMeasured"
                [ add (v "bits") n1
                , sub (pow n2 (add (v "bits") n1)) (sub (v "p") (v "c")), v "cb" ]
                ⨾ CX (add (mul n3 (v "bits")) n1) (add (mul n3 (add (v "bits") n1)) n2)
                ⨾ gc "conditionalAddP"
                    [ add (v "bits") n1, add (mul n3 (add (v "bits") n1)) n2, v "p", v "cb" ]
                ⨾ Circ.mz (add (mul n3 (add (v "bits") n1)) n2) (v "cb") }

    -- measurement release in the repo's order
  , { name := "mzDescending", params := ["W","base","stride","cb"]
    , doc := "mzList: `q::qs => seq (mzList qs) (mz q)` releases the list back to front"
    , body := forRange "k" n0 (v "W")
                (Circ.mz (add (v "base") (mul (v "stride") (sub (sub (v "W") n1) (v "k"))))
                         (add (v "cb") (v "k"))) }

    -- GE2021's Bennett read-add-release
  , { name := "babbushLookupAdd", params := ["w","W","bits","addrBase","ancBase","q","cb"]
    , doc := "QROM onto the Cuccaro addend (q+2j+2), Cuccaro add, then measure-release"
    , body := gc "unaryQROM" [ v "w", v "W", v "addrBase", v "ancBase"
                             , add (v "q") n2, n2, n0, n0, n0, v "cb" ]
                ⨾ gc "cuccaroAdder" [v "bits", v "q"]
                ⨾ gc "mzDescending" [v "W", add (v "q") n2, n2, v "cb"] }

  , { name := "contigWindowAddStep"
    , params := ["w","bits","dlogBase","addBase","ancBase","addrBase","yBase","j","tOff","cb"]
    , doc := "Gidney-2025 loop1 step: copy ; QROM ; relocated add ; release addend ; uncopy"
    , body := gc "copyWindowTo" [v "w", v "yBase", v "j", v "addrBase"]
                ⨾ gc "unaryQROM"
                    [v "w", v "bits", v "addrBase", v "ancBase", v "addBase", n1, n0, n0, v "tOff", v "cb"]
                ⨾ gc "relocAdder" [v "bits", v "dlogBase", v "addBase"]
                ⨾ gc "mzDescending" [v "bits", v "addBase", n1, v "cb"]
                ⨾ gc "copyWindowTo" [v "w", v "yBase", v "j", v "addrBase"] }

    -- Gidney-2025 loop1 ROW: seqAll over the window steps, window j reading table family j.
  , { name := "rowLoop1", params := ["w","bits","dlogBase","addBase","ancBase","addrBase","yBase","numWin","tBase","cb"]
    , doc := "seqAll ((range numWin).map (contigWindowAddStep .. (Tfam j) j))"
    , body := forRange "j" n0 (v "numWin")
                (gc "contigWindowAddStep"
                  [ v "w", v "bits", v "dlogBase", v "addBase", v "ancBase", v "addrBase"
                  , v "yBase", v "j", add (v "tBase") (mul (v "j") (pow n2 (v "w"))), v "cb" ]) }

    -- Gidney-2025 loop2: contiguous prepConst / prepMasked over the addend block.
  , { name := "cPrepConst", params := ["addBase","c","n"]
    , body := forRange "i" n0 (v "n")
                (ite (bitOf (v "c") (v "i")) (X (add (v "addBase") (v "i"))) skip) }

  , { name := "cPrepMasked", params := ["ctrlIdx","addBase","c","n"]
    , body := forRange "i" n0 (v "n")
                (ite (bitOf (v "c") (v "i"))
                  (CX (v "ctrlIdx") (add (v "addBase") (v "i"))) skip) }

  , { name := "contigSubConst", params := ["dlogBase","addBase","n","c"]
    , doc := "two's-complement subtract of c from the low n+1 contiguous bits"
    , body := gc "cPrepConst" [v "addBase", sub (pow n2 (add (v "n") n1)) (v "c"), add (v "n") n1]
                ⨾ gc "relocAdder" [add (v "n") n1, v "dlogBase", v "addBase"]
                ⨾ gc "cPrepConst" [v "addBase", sub (pow n2 (add (v "n") n1)) (v "c"), add (v "n") n1] }

  , { name := "contigGatedAddBack", params := ["dlogBase","addBase","n","c"]
    , doc := "add c back into the low n bits, gated on Q_dlog bit n"
    , body := gc "cPrepMasked" [add (v "dlogBase") (v "n"), v "addBase", v "c", v "n"]
                ⨾ gc "relocAdder" [v "n", v "dlogBase", v "addBase"]
                ⨾ gc "cPrepMasked" [add (v "dlogBase") (v "n"), v "addBase", v "c", v "n"] }

  , { name := "contigCompressStep", params := ["dlogBase","addBase","nlow","p","n"]
    , body := gc "contigSubConst"
                [ v "dlogBase", v "addBase", v "n"
                , mul (sub (v "p") n1) (pow n2 (sub (v "n") (v "nlow"))) ]
                ⨾ gc "contigGatedAddBack"
                [ v "dlogBase", v "addBase", v "n"
                , mul (sub (v "p") n1) (pow n2 (sub (v "n") (v "nlow"))) ] }

    -- GE2021's OTHER QROM: the X-flip enumeration lookup (not the AND tree).  Layout is the
    -- fixed unary-lookup frame: ctrl = 0, address bit i at 1+2i, AND-ancilla i at 1+2i+1.
  , { name := "prefixAndStep", params := ["i"]
    , doc := "CCX(parent, addr i, and i); parent = ctrl at i=0 else and (i-1)"
    , body := ite (nz (v "i"))
                (CCX (add (add n1 (mul n2 (sub (v "i") n1))) n1)
                     (add n1 (mul n2 (v "i")))
                     (add (add n1 (mul n2 (v "i"))) n1))
                (CCX n0 n1 n2) }

  , { name := "prefixAndCascade", params := ["n"]
    , doc := "step 0, 1, .., n-1 (ascending)"
    , body := forRange "i" n0 (v "n") (gc "prefixAndStep" [v "i"]) }

  , { name := "prefixAndUncompute", params := ["n"]
    , doc := "step n-1, n-2, .., 0 (descending)"
    , body := forRange "i" n0 (v "n") (gc "prefixAndStep" [sub (sub (v "n") n1) (v "i")]) }

  , { name := "addrFlipsX", params := ["w","val"]
    , doc := "X on address wires where val has a 0 bit; x_gates_from_indices reverses the list"
    , body := forRange "i" n0 (v "w")
                (ite (bitOf (v "val") (sub (sub (v "w") n1) (v "i")))
                  skip
                  (X (add n1 (mul n2 (sub (sub (v "w") n1) (v "i")))))) }

  , { name := "wordCnotsRev", params := ["W","posBase","posStride","ctrl","val"]
    , doc := "CX ctrl -> pos j for each set bit j of val, DESCENDING (cx_gates_from_indices)"
    , body := forRange "j" n0 (v "W")
                (ite (bitOf (v "val") (sub (sub (v "W") n1) (v "j")))
                  (CX (v "ctrl")
                      (add (v "posBase")
                           (mul (v "posStride") (sub (sub (v "W") n1) (v "j"))))) skip) }

  , { name := "unaryLookupIter", params := ["w","W","posBase","posStride","val","tOff"]
    , doc := "flips ; cascade ; word CNOTs ; uncompute ; flips"
    , body := gc "addrFlipsX" [v "w", v "val"]
                ⨾ gc "prefixAndCascade" [v "w"]
                ⨾ gc "wordCnotsRev" [ v "W", v "posBase", v "posStride"
                                      , mul n2 (v "w")
                                      , idx "T" (add (v "tOff") (v "val")) ]
                ⨾ gc "prefixAndUncompute" [v "w"]
                ⨾ gc "addrFlipsX" [v "w", v "val"] }

  , { name := "lookupReadAt", params := ["w","W","posBase","posStride","tOff"]
    , doc := "enumerate every address value; unary_lookup_multi_iteration runs them BACKWARDS"
    , body := forRange "u" n0 (pow n2 (v "w"))
                (gc "unaryLookupIter"
                  [ v "w", v "W", v "posBase", v "posStride"
                  , sub (sub (pow n2 (v "w")) n1) (v "u"), v "tOff" ]) }

    -- GE2021's windowed multiplier over the Cuccaro adder.
  , { name := "copyWindowStrided", params := ["w","yBase","j","addrBase","addrStride"]
    , doc := "copyWindow: y window j into the address register (address stride 2)"
    , body := forRange "i" n0 (v "w")
                (CX (add (add (v "yBase") (mul (v "j") (v "w"))) (v "i"))
                    (add (v "addrBase") (mul (v "addrStride") (v "i")))) }

  , { name := "lookupAddAt", params := ["w","W","bits","qStart","tOff"]
    , doc := "lookupAddAtOf: read (onto the Cuccaro addend) ; add ; unread"
    , body := gc "lookupReadAt" [v "w", v "W", add (v "qStart") n2, n2, v "tOff"]
                ⨾ gc "cuccaroAdder" [v "bits", v "qStart"]
                ⨾ gc "lookupReadAt" [v "w", v "W", add (v "qStart") n2, n2, v "tOff"] }

  , { name := "windowStep", params := ["w","W","bits","qStart","yBase","j","tOff"]
    , body := gc "copyWindowStrided" [v "w", v "yBase", v "j", n1, n2]
                ⨾ gc "lookupAddAt" [v "w", v "W", v "bits", v "qStart", v "tOff"]
                ⨾ gc "copyWindowStrided" [v "w", v "yBase", v "j", n1, n2] }

  , { name := "accYSwapG", params := ["bits","aBase","aStride","yBase","yStride"]
    , doc := "accYSwap: three CX cascades transposing the accumulator with the y register"
    , body := gc "cxCascade" [v "bits", v "aStride", v "aBase", v "yStride", v "yBase"]
                ⨾ gc "cxCascade" [v "bits", v "yStride", v "yBase", v "aStride", v "aBase"]
                ⨾ gc "cxCascade" [v "bits", v "aStride", v "aBase", v "yStride", v "yBase"] }

  , { name := "copyWindowAt", params := ["w","srcBase","j","aOff"]
    , doc := "copy window j of src into address wires 1+2*(aOff+i)"
    , body := forRange "i" n0 (v "w")
                (CX (add (add (v "srcBase") (mul (v "j") (v "w"))) (v "i"))
                    (add n1 (mul n2 (add (v "aOff") (v "i"))))) }

  , { name := "expWindowStep", params := ["wE","wM","bits","qStart","yBase","eBase","k","j","tOff"]
    , doc := "copy mul-window ; copy exp-window ; lookup-add ; uncopy ; uncopy"
    , body := gc "copyWindowAt" [v "wM", v "yBase", v "j", n0]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "lookupAddAt"
                      [ add (v "wE") (v "wM"), v "bits", v "bits", v "qStart", v "tOff" ]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "copyWindowAt" [v "wM", v "yBase", v "j", n0] }

  , { name := "expWindowPass", params := ["wE","wM","bits","qStart","yBase","eBase","k","numWin","tBase","tSize"]
    , doc := "fold the exponent-window step over the mul-windows, table family per j"
    , body := forRange "j" n0 (v "numWin")
                (gc "expWindowStep"
                  [ v "wE", v "wM", v "bits", v "qStart", v "yBase", v "eBase", v "k", v "j"
                  , add (v "tBase") (mul (v "j") (v "tSize")) ]) }

  , { name := "expWindowInPlace", params := ["wE","wM","bits","numWin","k","span","tSize"]
    , doc := "one in-place windowed round: forward pass ; acc<->y swap ; uncompute pass"
    , body :=
        gc "expWindowPass"
          [ v "wE", v "wM", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span")
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span"))
                (mul (v "numWin") (v "wM"))
          , v "k", v "numWin"
          , (mul (mul (mul n2 (v "k")) (v "numWin")) (v "tSize"))
          , v "tSize" ]
        ⨾ gc "accYSwapG"
          [ v "bits", add (add n1 (mul n2 (add (v "wE") (v "wM")))) n1, n2
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span"), n1 ]
        ⨾ gc "expWindowPass"
          [ v "wE", v "wM", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span")
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span"))
                (mul (v "numWin") (v "wM"))
          , v "k", v "numWin"
          , (mul (add (mul n2 (v "k")) n1) (mul (v "numWin") (v "tSize")))
          , v "tSize" ] }

  , { name := "windowedExpInPlace", params := ["wE","wM","bits","numWin","nE","span","tSize"]
    , doc := "windowedExpInPlaceQ: the nE-fold chain of in-place quantum-selected rounds"
    , body := forRange "k" n0 (v "nE")
                (gc "expWindowInPlace"
                  [ v "wE", v "wM", v "bits", v "numWin", v "k", v "span", v "tSize" ]) }

  , { name := "windowedMul", params := ["w","W","bits","qStart","yBase","numWin","tSize"]
    , doc := "windowedMulOf: a fold of window steps, window j reading table family j"
    , body := forRange "j" n0 (v "numWin")
                (gc "windowStep"
                  [ v "w", v "W", v "bits", v "qStart", v "yBase", v "j"
                  , mul (v "j") (v "tSize") ]) }

    -- Gidney-2025 loop4: lookup-SUBTRACT (via the complement table) then a modular reduce.
  , { name := "contigReduceGate", params := ["accBase","addBase","flagPos","n","trunc","cb"]
    , doc := "copy the borrow bit to the flag ; masked add-back of trunc ; release the flag"
    , body := CX (add (v "accBase") (v "n")) (v "flagPos")
                ⨾ gc "cPrepMasked" [v "flagPos", v "addBase", v "trunc", add (v "n") n1]
                ⨾ gc "relocAdder" [add (v "n") n1, v "accBase", v "addBase"]
                ⨾ gc "cPrepMasked" [v "flagPos", v "addBase", v "trunc", add (v "n") n1]
                ⨾ Circ.mz (v "flagPos") (v "cb") }

  , { name := "contigLookupSubStep"
    , params := ["w4","n","accBase","addBase","ancBase","addrBase","residBase","flagPos","trunc","j","tOff","cb"]
    , doc := "one loop4 window: windowed add of the COMPLEMENT table, then the reduce gate"
    , body := gc "contigWindowAddStep"
                [ v "w4", add (v "n") n1, v "accBase", v "addBase", v "ancBase"
                , v "addrBase", v "residBase", v "j", v "tOff", v "cb" ]
                ⨾ gc "contigReduceGate"
                [ v "accBase", v "addBase", v "flagPos", v "n", v "trunc", v "cb" ] }

  , { name := "rowLoop4"
    , params := ["w4","n","accBase","addBase","ancBase","addrBase","residBase","flagPos","trunc","numWin4","tSize","tBase","cb"]
    , doc := "seqAll over the loop4 windows, window j reading table family j"
    , body := forRange "j" n0 (v "numWin4")
                (gc "contigLookupSubStep"
                  [ v "w4", v "n", v "accBase", v "addBase", v "ancBase", v "addrBase"
                  , v "residBase", v "flagPos", v "trunc", v "j"
                  , add (v "tBase") (mul (v "j") (v "tSize")), v "cb" ]) }

    -- ============================================================================
    -- THE COSET / RUNWAY PREP, AS AN ACTUAL CIRCUIT FROM |0..0>.
    --
    -- Target (Zalka/Gidney):  cosetState dim N cm k = (1/sqrt 2^cm) * sum_{j<2^cm} |k + j*N>.
    --
    -- The repo builds this with `cosetStatePrep = npar_H cm ; permGate (prepPerm ..)`, where
    -- `permGate` is Mathlib's GENERIC `Equiv.Perm.swapFactors` decomposition of a permutation
    -- of `Fin (2^(cm+rest))`.  That is correct but (a) noncomputable and (b) up to
    -- `2^(cm+rest) - 1` transpositions -- about 2^2048 gates at GE2021 scale -- and NO resource
    -- theorem exists for it (checked: no tcount/toffoli lemma anywhere, and no prep term in the
    -- GE2021 ledger).
    --
    -- Written as an actual circuit it is cheap, because k + j*N is an in-place affine map and
    -- RSA's N is ODD, hence invertible mod 2^bits:
    --     H^cm on the low cm wires        -> sum_j |j>
    --     in-place multiply by N          -> sum_j |j*N>
    --     add the constant k              -> sum_j |k + j*N>
    -- The in-place multiply is the repo's own compute ; swap ; uncompute-with-inverse pattern.
  , { name := "ctrlAddConst", params := ["bits","c","ctrlIdx","accBase","addBase"]
    , doc := "acc += c iff ctrlIdx: masked load ; relocated add ; unload"
    , body := gc "cPrepMasked" [v "ctrlIdx", v "addBase", v "c", v "bits"]
                ⨾ gc "relocAdder" [v "bits", v "accBase", v "addBase"]
                ⨾ gc "cPrepMasked" [v "ctrlIdx", v "addBase", v "c", v "bits"] }

  , { name := "addConstInto", params := ["bits","c","accBase","addBase"]
    , doc := "acc += c (unconditional): load ; relocated add ; unload"
    , body := gc "cPrepConst" [v "addBase", v "c", v "bits"]
                ⨾ gc "relocAdder" [v "bits", v "accBase", v "addBase"]
                ⨾ gc "cPrepConst" [v "addBase", v "c", v "bits"] }

  , { name := "mulAccConst", params := ["bits","c","srcBase","accBase","addBase"]
    , doc := "acc += c * src  (shift-and-add over the source bits)"
    , body := forRange "i" n0 (v "bits")
                (gc "ctrlAddConst"
                  [ v "bits", mod (mul (v "c") (pow n2 (v "i"))) (pow n2 (v "bits"))
                  , add (v "srcBase") (v "i"), v "accBase", v "addBase" ]) }

  , { name := "mulInPlaceConst", params := ["bits","c","cinv","regBase","accBase","addBase"]
    , doc := "reg := c * reg mod 2^bits, in place (needs c odd): compute ; swap ; uncompute"
    , body := gc "mulAccConst" [v "bits", v "c", v "regBase", v "accBase", v "addBase"]
                ⨾ gc "accYSwapG" [v "bits", v "regBase", n1, v "accBase", n1]
                ⨾ gc "mulAccConst"
                      [ v "bits", mod (sub (pow n2 (v "bits")) (v "cinv")) (pow n2 (v "bits"))
                      , v "regBase", v "accBase", v "addBase" ] }

  , { name := "cosetPrepFromZero", params := ["bits","cm","N","Ninv","k","regBase","accBase","addBase"]
    , doc := "|0..0> -> (1/sqrt 2^cm) sum_{j<2^cm} |k + j*N>  -- the runway prep, as a circuit"
    , body := gc "hadamards" [v "regBase", v "cm"]
                ⨾ gc "mulInPlaceConst"
                      [ v "bits", v "N", v "Ninv", v "regBase", v "accBase", v "addBase" ]
                ⨾ gc "addConstInto" [v "bits", v "k", v "regBase", v "addBase"] }

    -- loop3: the per-prime windowed modular exponentiation `pow(g_i, Q_dlog, p)`.
    -- STRUCTURALLY a windowed accumulate like loop1, but the repo's object is
    -- `rowLoop3QuantumModPE = measWindowedExpModPE ..`, which we have NOT transcribed.
    -- So this gadget is the right SHAPE but is NOT welded -- flagged, not claimed.
  , { name := "rowLoop3", params := ["w","bits","dlogBase","addBase","ancBase","addrBase","yBase","numWin","cb"]
    , doc := "loop3 (NOT WELDED): windowed modexp mod p, same window-step shape as loop1"
    , body := forRange "j" n0 (v "numWin")
                (gc "contigWindowAddStep"
                  [ v "w", v "bits", v "dlogBase", v "addBase", v "ancBase", v "addrBase"
                  , v "yBase", v "j", mul (v "j") (pow n2 (v "w")), v "cb" ]) }

    -- ================= Gidney-2025 loop3: the measured mod-p windowed modexp =================
    -- Chain (repo): rowLoop3QuantumModPE = measWindowedExpModPE
    --   = fold_k measExpWindowModPInPlaceOfE
    --   = pass(Tfwd) ; accYSwap cuccaroAdder ; pass(Tinv)
    --   pass = fold_j measExpWindowModPStepOf = measExpWindowModNStepOf
    --        = copyWindowAt(wM,y,j,0) ; copyWindowAt(wE,e,k,wM) ; measModNLookupAddStep
    --        ; copyWindowAt(wE,e,k,wM) ; copyWindowAt(wM,y,j,0)
  , { name := "cucPrepConstRead", params := ["bits","q","c"]
    , doc := "cuccaro_prepareConstRead: X on read wires q+2i+2 where c has a bit"
    , body := forRange "i" n0 (v "bits")
                (ite (bitOf (v "c") (v "i"))
                  (X (add (add (v "q") (mul n2 (v "i"))) n2)) skip) }

  , { name := "sqirPrepMaskedRead", params := ["bits","q","c","flagPos"]
    , doc := "sqir_prepareMaskedConstRead: CX flag -> q+2i+2 where c has a bit"
    , body := forRange "i" n0 (v "bits")
                (ite (bitOf (v "c") (v "i"))
                  (CX (v "flagPos") (add (add (v "q") (mul n2 (v "i"))) n2)) skip) }

  , { name := "cuccaroMAJinv", params := ["a","b","c"]
    , doc := "MAJ_inv a b c = CCX a b c ; CX c a ; CX c b"
    , body := CCX (v "a") (v "b") (v "c") ⨾ CX (v "c") (v "a") ⨾ CX (v "c") (v "b") }

  , { name := "cuccaroMajChainInv", params := ["n","q"]
    , doc := "MAJ_inv on the triple at q+2(n-1-k), DESCENDING (repo recurses tail-first)"
    , body := forRange "k" n0 (v "n")
                (gc "cuccaroMAJinv"
                  [ add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))
                  , add (add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))) n1
                  , add (add (v "q") (mul n2 (sub (sub (v "n") n1) (v "k")))) n2 ]) }

  , { name := "targetComplement", params := ["bits","q"]
    , doc := "X on every target wire q+2i+1, ascending"
    , body := forRange "i" n0 (v "bits") (X (add (add (v "q") (mul n2 (v "i"))) n1)) }

  , { name := "sqirCompareConst", params := ["bits","q","N","flagPos"]
    , doc := "sqir_style_compareConst_candidate"
    , body := gc "cucPrepConstRead" [v "bits", v "q", sub (pow n2 (v "bits")) (v "N")]
                ⨾ gc "cuccaroMajChain" [v "bits", v "q"]
                ⨾ CX (add (v "q") (mul n2 (v "bits"))) (v "flagPos")
                ⨾ gc "cuccaroMajChainInv" [v "bits", v "q"]
                ⨾ gc "cucPrepConstRead" [v "bits", v "q", sub (pow n2 (v "bits")) (v "N")] }

  , { name := "sqirCondAddConst", params := ["bits","q","N","flagPos"]
    , doc := "sqir_conditionalAddConstGate: masked read ; cuccaro add ; masked read"
    , body := gc "sqirPrepMaskedRead" [v "bits", v "q", v "N", v "flagPos"]
                ⨾ gc "cuccaroAdder" [v "bits", v "q"]
                ⨾ gc "sqirPrepMaskedRead" [v "bits", v "q", v "N", v "flagPos"] }

  , { name := "modNReduceFlag", params := ["bits","q","N","flagPos"]
    , doc := "compare vs N into the flag, then conditional subtract of N"
    , body := gc "sqirCompareConst" [v "bits", v "q", v "N", v "flagPos"]
                ⨾ gc "sqirCondAddConst"
                      [ v "bits", v "q", sub (pow n2 (v "bits")) (v "N"), v "flagPos" ] }

  , { name := "regCompareXor", params := ["bits","q","flagPos"]
    , body := gc "targetComplement" [v "bits", v "q"]
                ⨾ gc "cuccaroMajChain" [v "bits", v "q"]
                ⨾ CX (add (v "q") (mul n2 (v "bits"))) (v "flagPos")
                ⨾ gc "cuccaroMajChainInv" [v "bits", v "q"]
                ⨾ gc "targetComplement" [v "bits", v "q"] }

  , { name := "measModNLookupAddStep", params := ["w","bits","N","q","flagPos","tOff","cb"]
    , doc := "read ; add ; measure-clear ; mod-N reduce ; read ; compare ; measure-clear"
    , body := gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"]
                ⨾ gc "cuccaroAdder" [v "bits", v "q"]
                ⨾ gc "mzDescending" [v "bits", add (v "q") n2, n2, v "cb"]
                ⨾ gc "modNReduceFlag" [v "bits", v "q", v "N", v "flagPos"]
                ⨾ gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"]
                ⨾ gc "regCompareXor" [v "bits", v "q", v "flagPos"]
                ⨾ gc "mzDescending" [v "bits", add (v "q") n2, n2, v "cb"] }

  , { name := "measExpWindowModNStep"
    , params := ["wE","wM","bits","N","q","yBase","eBase","flagPos","k","j","tOff","cb"]
    , body := gc "copyWindowAt" [v "wM", v "yBase", v "j", n0]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "measModNLookupAddStep"
                      [ add (v "wE") (v "wM"), v "bits", v "N", v "q", v "flagPos"
                      , v "tOff", v "cb" ]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "copyWindowAt" [v "wM", v "yBase", v "j", n0] }

  , { name := "measWindowedExpModPPass"
    , params := ["wE","wM","p","bits","q","yBase","eBase","flagPos","k","numWin","tBase","tSize","cb"]
    , body := forRange "j" n0 (v "numWin")
                (gc "measExpWindowModNStep"
                  [ v "wE", v "wM", v "bits", v "p", v "q", v "yBase", v "eBase", v "flagPos"
                  , v "k", v "j", add (v "tBase") (mul (v "j") (v "tSize")), v "cb" ]) }

    -- one in-place round: pass(Tfwd) ; accYSwap cuccaroAdder ; pass(Tinv).
    -- Layout is the repo's: q = 1+2(wE+wM), yBase = q + (2*bits+1),
    -- flagPos = yBase + numWin*wM + numExpWin*wE.
  , { name := "measExpWindowModPInPlace"
    , params := ["wE","wM","p","bits","numWin","numExpWin","eBase","k","tSize","tBase","cb"]
    , body :=
        gc "measWindowedExpModPPass"
          [ v "wE", v "wM", v "p", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1)
          , v "eBase"
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1))
                (add (mul (v "numWin") (v "wM")) (mul (v "numExpWin") (v "wE")))
          , v "k", v "numWin"
          , add (v "tBase") (mul (mul (mul n2 (v "k")) (v "numWin")) (v "tSize"))
          , v "tSize", v "cb" ]
        ⨾ gc "accYSwapG"
          [ v "bits", add (add n1 (mul n2 (add (v "wE") (v "wM")))) n1, n2
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1), n1 ]
        ⨾ gc "measWindowedExpModPPass"
          [ v "wE", v "wM", v "p", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1)
          , v "eBase"
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1))
                (add (mul (v "numWin") (v "wM")) (mul (v "numExpWin") (v "wE")))
          , v "k", v "numWin"
          , add (v "tBase") (mul (add (mul n2 (v "k")) n1) (mul (v "numWin") (v "tSize")))
          , v "tSize", v "cb" ] }

  , { name := "rowLoop3QuantumModPE"
    , params := ["w3","p","bits","numWin","numExpWin","eBase","tSize","tBase","cb"]
    , doc := "THE loop3 object: the nE-fold chain of in-place mod-p windowed rounds"
    , body := forRange "k" n0 (v "numExpWin")
                (gc "measExpWindowModPInPlace"
                  [ v "w3", v "w3", v "p", v "bits", v "numWin", v "numExpWin", v "eBase"
                  , v "k", v "tSize", v "tBase", v "cb" ]) }

    -- The REVERSIBLE twin of loop3 (`rowLoop3Rev` = measWindowedExpModPERev).  Identical to the
    -- measured chain except the two measure-clears become full reversible un-reads, so the step
    -- has FOUR `lookupReadAt`s.  `unloop3Contig` is `Gate.reverse` of this twin, not of the
    -- measured object -- they are different circuits by construction.
  , { name := "modNLookupAddStep", params := ["w","bits","N","q","flagPos","tOff"]
    , body := gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"]
                ⨾ gc "cuccaroAdder" [v "bits", v "q"]
                ⨾ gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"]
                ⨾ gc "modNReduceFlag" [v "bits", v "q", v "N", v "flagPos"]
                ⨾ gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"]
                ⨾ gc "regCompareXor" [v "bits", v "q", v "flagPos"]
                ⨾ gc "lookupReadAt" [v "w", v "bits", add (v "q") n2, n2, v "tOff"] }

  , { name := "expWindowModNStepRev"
    , params := ["wE","wM","bits","N","q","yBase","eBase","flagPos","k","j","tOff"]
    , body := gc "copyWindowAt" [v "wM", v "yBase", v "j", n0]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "modNLookupAddStep"
                      [ add (v "wE") (v "wM"), v "bits", v "N", v "q", v "flagPos", v "tOff" ]
                ⨾ gc "copyWindowAt" [v "wE", v "eBase", v "k", v "wM"]
                ⨾ gc "copyWindowAt" [v "wM", v "yBase", v "j", n0] }

  , { name := "expModPPassRev"
    , params := ["wE","wM","p","bits","q","yBase","eBase","flagPos","k","numWin","tBase","tSize"]
    , body := forRange "j" n0 (v "numWin")
                (gc "expWindowModNStepRev"
                  [ v "wE", v "wM", v "bits", v "p", v "q", v "yBase", v "eBase", v "flagPos"
                  , v "k", v "j", add (v "tBase") (mul (v "j") (v "tSize")) ]) }

  , { name := "expWindowModPInPlaceRev"
    , params := ["wE","wM","p","bits","numWin","numExpWin","eBase","k","tSize","tBase"]
    , body :=
        gc "expModPPassRev"
          [ v "wE", v "wM", v "p", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1)
          , v "eBase"
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1))
                (add (mul (v "numWin") (v "wM")) (mul (v "numExpWin") (v "wE")))
          , v "k", v "numWin"
          , add (v "tBase") (mul (mul (mul n2 (v "k")) (v "numWin")) (v "tSize")), v "tSize" ]
        ⨾ gc "accYSwapG"
          [ v "bits", add (add n1 (mul n2 (add (v "wE") (v "wM")))) n1, n2
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1), n1 ]
        ⨾ gc "expModPPassRev"
          [ v "wE", v "wM", v "p", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1)
          , v "eBase"
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (add (mul n2 (v "bits")) n1))
                (add (mul (v "numWin") (v "wM")) (mul (v "numExpWin") (v "wE")))
          , v "k", v "numWin"
          , add (v "tBase") (mul (add (mul n2 (v "k")) n1) (mul (v "numWin") (v "tSize"))), v "tSize" ] }

  , { name := "rowLoop3Rev", params := ["w3","p","bits","numWin","numExpWin","eBase","tSize","tBase"]
    , doc := "the reversible twin of loop3; unloop3Contig = Gate.reverse of THIS"
    , body := forRange "k" n0 (v "numExpWin")
                (gc "expWindowModPInPlaceRev"
                  [ v "w3", v "w3", v "p", v "bits", v "numWin", v "numExpWin", v "eBase"
                  , v "k", v "tSize", v "tBase" ]) }

  , { name := "perPrimeBody"
    , params := ["w1","reg","dlogBase","addBase","ancBase","addrBase","yBase","numWin1","tBase1"
                ,"nlow","p"
                ,"w3","bits3","numWin3","numExpWin3","eBase3","tSize3","tBase3"
                ,"w4","n4","accBase","addBase4","ancBase4","addrBase4","srcBase","qResBase"
                ,"flagPos4","trunc","numWin4","tSize4","tBase4","cb"]
    , doc := "the paper's per-prime loop body == the repo's `perPrimeBodyEGate`"
    , body :=
        gc "rowLoop1" [ v "w1", v "reg", v "dlogBase", v "addBase", v "ancBase", v "addrBase"
                      , v "yBase", v "numWin1", v "tBase1", v "cb" ]
        ⨾ gc "rowLoop2" [v "dlogBase", v "addBase", v "reg", v "nlow", v "p"]
        ⨾ gc "rowLoop3QuantumModPE"
            [ v "w3", v "p", v "bits3", v "numWin3", v "numExpWin3", v "eBase3"
            , v "tSize3", v "tBase3", v "cb" ]
        ⨾ gc "copyResidueUp" [mul (v "numWin4") (v "w4"), v "srcBase", v "qResBase"]
        ⨾ gc "rowLoop4"
            [ v "w4", v "n4", v "accBase", v "addBase4", v "ancBase4", v "addrBase4"
            , v "qResBase", v "flagPos4", v "trunc", v "numWin4", v "tSize4", v "tBase4"
            , v "cb" ]
        ⨾ gc "copyResidueUp" [mul (v "numWin4") (v "w4"), v "srcBase", v "qResBase"]
        ⨾ Circ.inv (gc "rowLoop3Rev"
            [ v "w3", v "p", v "bits3", v "numWin3", v "numExpWin3", v "eBase3"
            , v "tSize3", v "tBase3" ])
        ⨾ Circ.inv (gc "rowLoop2" [v "dlogBase", v "addBase", v "reg", v "nlow", v "p"]) }

  , { name := "copyResidueUp", params := ["W","srcBase","qResBase"]
    , doc := "copyWindowTo W srcBase 0 (qResBase + k) -- lift the residue to the loop4 register"
    , body := forRange "i" n0 (v "W")
                (CX (add (v "srcBase") (v "i")) (add (v "qResBase") (v "i"))) }

    -- The Griffiths-Niu semi-classical QFT stage for ONE exponent bit, INTERLEAVED with the
    -- multiplications and using a single RECYCLED wire.  GE2021 sec. "the QFT can be
    -- implemented semi-classically and interleaved with the controlled modular
    -- multiplications" (main.tex:528); "the exponent qubits must be phased according to
    -- measurements on previous exponent qubits" (main.tex:1013).
  , { name := "scPhaseFromPrior", params := ["eWire","i","Le","cb"]
    , doc := "classically-controlled Rz into eWire from every ALREADY-measured higher bit"
    , body := forRange "t" n0 (sub (sub (v "Le") n1) (v "i"))
                (Circ.cphaseC (add (v "cb") (sub (sub (v "Le") n1) (v "t")))
                              (v "eWire")
                              (sub (sub (sub (v "Le") n1) (v "t")) (v "i"))) }

  , { name := "scRecycledStage", params := ["eWire","i","Le","cb"]
    , doc := "prepare |+> ; (caller multiplies) is done OUTSIDE ; phase ; H ; measure"
    , body := gc "scPhaseFromPrior" [v "eWire", v "i", v "Le", v "cb"]
                ⨾ H (v "eWire")
                ⨾ measure (v "eWire") (add (v "cb") (v "i")) }

  , { name := "rowLoop2", params := ["dlogBase","addBase","bits","nlow","p"]
    , doc := "fold contigCompressStep over n from bits-1 DOWN to nlow"
    , body := forRange "t" n0 (sub (v "bits") (v "nlow"))
                (gc "contigCompressStep"
                  [ v "dlogBase", v "addBase", v "nlow", v "p"
                  , sub (sub (v "bits") n1) (v "t") ]) }
  ]

/-! ## §3. GE2021 — Ekera-Hastad order finding (20M noisy qubits)

Two exponent registers of variable per-window widths.  The widths and the register offsets are
ARRAY PARAMETERS (`w[·]`, `off[·]`) — a prefix sum is just another array supplied by the
environment, which is why no summation operator is needed in the language. -/

/-- **GE2021 -- Ekera-Hastad order finding with an INTERLEAVED, RECYCLED semi-classical QFT.**

    main.tex:478  two exponents of lengths 2m and m
    main.tex:485  each register initialized to a uniform superposition
    main.tex:528  "the QFT can be implemented semi-classically and INTERLEAVED with the
                   controlled modular multiplications"
    main.tex:1013 "the exponent qubits must be phased according to measurements on previous
                   exponent qubits"
    main.tex:572/608  the exponent qubits are RECYCLED -- only O(lg n) are live at a time

    So the exponent register is NOT held whole and QFT'd at the end.  One recycled wire per
    register is prepared in |+>, used as the control for its multiplication round, phased from
    the already-measured higher bits, then H'd and measured.  That recycling is what buys the
    20M-qubit figure, so a trailing-QFT version would misrepresent the paper's headline claim.

    An earlier version of this file did exactly that (hadamards ; rounds ; scIQFT ; scIQFT). -/
private def ehRecycledRegister (nBits eWire cbBase : GExpr) : Circ :=
  forRange "t" n0 nBits
    ( -- i = nBits-1-t : process from the most significant bit down
      H eWire
      ⨾ ctrl eWire
          (gc "ehWindowRound"
            [ idx "w" (sub (sub nBits n1) (var "t")), v "bits", v "yBase", v "addrBase"
            , v "ancBase", v "accBase", v "numWin", v "cb" ])
      ⨾ gc "scRecycledStage"
          [ eWire, sub (sub nBits n1) (var "t"), nBits, cbBase ] )

def ge2021Program : Circ :=
  -- the coset/runway input, as an explicit circuit from |0..0>
  gc "cosetPrepFromZero"
      [ v "bits", v "cm", v "N", v "Ninv", v "k", v "regBase", v "accBase", v "addBase" ]
  -- register 1 (length LY) and register 2 (length LX): two INDEPENDENT semi-classical QFTs,
  -- each interleaved with its own multiplication rounds on one recycled wire.
  ⨾ ehRecycledRegister (idx "off" n0) (v "eWireY") (v "cbY")
  ⨾ ehRecycledRegister (idx "off" n1) (v "eWireX") (v "cbX")

/-! ## §4. Gidney 2025 — the CFS/RNS modexp (< 1M noisy qubits)

The eight-row loop schedule.  `P[·]` (RNS primes), `C[·]` (per-window constants) and `T[·]`
(lookup rows) are ARRAY PARAMETERS — they have no closed form, which is the only reason the
language needs array-valued parameters at all. -/

/-- **The per-prime body** -- the paper's `for i in range(len(conf.periods))` loop body, in the
    paper's own order (detailed_example_code.py `approx_modexp`):

        loop1 ; loop2 ; loop3 ; copyResidueUp ; loop4 ; copyResidueUp ; unloop3 ; unloop2

    This is also exactly the repo's `perPrimeBodyEGate`.  NOTE the earlier version of this file
    had the six stages as SEQUENTIAL TOP-LEVEL ROWS (all loop1s, then all loop2s, ...), which is
    the shape of `gidney2025RealModexp` -- a RESOURCE object sequenced over the paper's cost
    TABLE (tbl:subroutine-tallies), not over its control flow.  That was wrong as a spec. -/
private def perPrimeBodyCall : Circ :=
  gc "perPrimeBody"
    [ v "w1", v "reg", v "dlogBase", v "addBase", v "ancBase", v "addrBase", v "yBase"
    , v "numWin1", v "tBase1", v "nlow", idx "Pf" (v "i")
    , v "w3", v "reg", v "numWin3", v "numExpWin3", v "dlogBase", v "tSize3", v "tBase3"
    , v "w4", v "n4", v "accBase", v "addBase", v "ancBase", v "addrBase", v "srcBase"
    , v "qResBase", v "flagPos", v "trunc", v "numWin4", v "tSize4", v "tBase4", v "cb" ]

/-- **Gidney 2025 -- the CFS/RNS approximate modular exponentiation.**

    Faithful to `detailed_example_code.py::approx_modexp`: the six stages are nested INSIDE the
    loop over the RNS primes, followed by the final `loop1` uncompute of `Q_dlog` and the
    deferred phase-correction sweep over the loop1 lookup vents. -/
def gidney2025Program : Circ :=
  forRange "i" n0 (v "P") perPrimeBodyCall
    -- final `loop1(i = len(periods))` uncompute of Q_dlog
    ⨾ gc "rowLoop1"
        [ v "w1", v "reg", v "dlogBase", v "addBase", v "ancBase", v "addrBase", v "yBase"
        , v "numWin1", v "tBase1", v "cb" ]
    -- `Q_dlog.del_by_equal_to(0)`
    ⨾ forRange "k" n0 (v "reg") (Circ.mz (add (v "dlogBase") (v "k")) (v "cb"))
    -- deferred phase corrections: qpu.z(loop1_vent[j, Q_k])
    ⨾ forRange "j" n0 (v "numWin1")
        (forRange "b" n0 (v "w1")
          (Circ.Z (add (add (v "yBase") (mul (v "j") (v "w1"))) (v "b"))))

/-! ## §5. Tests -/

/-- Concrete array parameters. -/
def arrs : ArrEnv :=
  [ ("w",  fun k => [2,2,3].getD k 0)          -- per-window exponent widths
  , ("off", fun k => [4,2].getD k 0)           -- the two register widths (a prefix sum)
  , ("Pf", fun k => [3,5,7,11,13].getD k 0)    -- RNS primes
  , ("Cf", fun k => k % 3)
  , ("T",  fun a => (5 * a + 3) % 16) ]

-- THE HEADLINE CLAIM: no escape hatch anywhere.
#guard
  let bad := gidneyGadgets.filter (fun d => !(d.body.wellScoped d.params ["T"]))
  chk! s!"all {gidneyGadgets.length} gadgets wellScoped, and the language HAS no `prim` (offenders: {bad.map (·.name)})"
    bad.isEmpty

#guard chk! "GE2021 wellScoped against its declared parameters + arrays"
  (ge2021Program.wellScoped
    ["bits","cm","N","Ninv","k","regBase","accBase","addBase","yBase","addrBase","ancBase",
     "numWin","cb","eWireY","cbY","eWireX","cbX"] ["off","w"])

#guard chk! "Gidney2025 wellScoped against its declared parameters + arrays"
  (gidney2025Program.wellScoped
    ["P","w1","w3","w4","reg","nlow","numWin1","numWin3","numWin4","n4","dlogBase",
     "addBase","ancBase","addrBase","yBase","srcBase","qResBase","accBase","flagPos",
     "trunc","tSize4","numExpWin3","tSize3","tBase1","tBase3","tBase4","cb"] ["Pf"])

def ge2021Env : VarEnv :=
  [ ("bits",8), ("cm",3), ("N",15), ("Ninv",4111), ("k",7)
  , ("regBase",0), ("accBase",20), ("addBase",40), ("yBase",70), ("addrBase",1)
  , ("ancBase",60), ("numWin",2), ("cb",0)
  , ("eWireY",100), ("cbY",0), ("eWireX",101), ("cbX",40) ]

def g2025Env : VarEnv :=
  [ ("P",2), ("w1",2), ("w3",2), ("w4",2), ("reg",4), ("nlow",2)
  , ("numWin1",2), ("numWin3",2), ("numWin4",2), ("n4",3)
  , ("dlogBase",0), ("addBase",30), ("ancBase",20), ("addrBase",12), ("yBase",50)
  , ("srcBase",80), ("qResBase",90), ("accBase",0), ("flagPos",70)
  , ("trunc",11), ("tSize4",4), ("numExpWin3",1), ("tSize3",16), ("tBase1",0), ("tBase3",1000), ("tBase4",2000), ("cb",0) ]

#guard chk! "GE2021 instantiates to a call-free concrete circuit"
  (Circ.noCall (inst gidneyGadgets arrs ge2021Env ge2021Program))

#guard chk! "Gidney2025 instantiates to a call-free concrete circuit"
  (Circ.noCall (inst gidneyGadgets arrs g2025Env gidney2025Program))

/-- Cost of an instantiated gadget. -/
def costOf (env : VarEnv) (c : Circ) : Cost := (inst gidneyGadgets arrs env c).cost [] arrs

-- Faithfulness: the published closed-form counts, read off our own AST.
#guard
  let c8 := costOf [] (gc "gidneyAddMeasured" [lit 8, lit 0])
  let c16 := costOf [] (gc "gidneyAddMeasured" [lit 16, lit 0])
  let c32 := costOf [] (gc "gidneyAddMeasured" [lit 32, lit 0])
  chk! s!"Gidney adder = n Toffoli: t(8)/7={c8.t/7}, t(16)/7={c16.t/7}, t(32)/7={c32.t/7}"
    (c8.t == 7*8 && c16.t == 7*16 && c32.t == 7*32)

#guard
  let q := fun d => costOf [] (gc "unaryQROM"
    [lit d, lit 6, lit 1, lit (1+d), lit (1+2*d), lit 1, lit 0, lit 0, lit 0, lit 0])
  let c2 := q 2; let c4 := q 4; let c6 := q 6
  chk! s!"Babbush QROM = 2^d-1 Toffoli: d=2→{c2.t/7}, d=4→{c4.t/7}, d=6→{c6.t/7}"
    (c2.t == 7*(2^2-1) && c4.t == 7*(2^4-1) && c6.t == 7*(2^6-1))

-- The semi-classical QFT, now a REAL circuit: w H, w measurements, w(w-1)/2 rotations.
#guard
  let s5 := costOf [] (gc "scIQFT" [lit 0, lit 5, lit 0])
  let s8 := costOf [] (gc "scIQFT" [lit 0, lit 8, lit 0])
  chk! s!"scIQFT = w(w-1)/2 rotations: w=5→{s5.rot}, w=8→{s8.rot}; H={s5.cliff}, meas={s5.meas}"
    (s5.rot == 10 && s8.rot == 28 && s5.cliff == 5 && s5.meas == 5)

-- `mz` is derived, and it really does reset: measure into a bit, then flip back if it read 1.
#guard chk! "derived `mz` resets the qubit (was a language primitive, now a definition)"
  ((Circ.mz (lit 2) (lit 0)).runOn [] arrs 4 0b1111 == [true,true,false,true])

-- The basis semantics refuses H (not diagonal); Rz is diagonal so bit values are exact.
#guard chk! "basisDefined rejects H, accepts Rz/measure/cif"
  (!(H (lit 0)).basisDefined
   && (Rz (lit 0) (lit 1) ⨾ measure (lit 0) (lit 0) ⨾ cif (lit 0) (X (lit 1))).basisDefined)

-- Classical feedback works end to end: measure a 1, feed it forward, flip another wire.
#guard chk! "measurement-based feedback: measure q0=1 → cif → X q3"
  ((measure (lit 0) (lit 0) ⨾ cif (lit 0) (X (lit 3))).runOn [] arrs 4 0b0001
     == [true,false,false,true])

#guard chk! "... and does nothing when the measured bit is 0"
  ((measure (lit 0) (lit 0) ⨾ cif (lit 0) (X (lit 3))).runOn [] arrs 4 0b0000
     == [false,false,false,false])

-- Derived gates really are derived.
#guard chk! "CZ = ctrl+Rz, cphase = ctrl+Rz, Z = Rz 0 (definitional)"
  (Circ.CZ (lit 0) (lit 1) == ctrl (lit 0) (Rz (lit 1) (lit 0))
   && Circ.cphase (lit 0) (lit 1) (lit 3) == ctrl (lit 0) (Rz (lit 1) (lit 3))
   && Circ.Z (lit 5) == Rz (lit 5) (lit 0))

/-! ### The three loop forms — same action, three `seq` association shapes.

`forRangeH` (head-first) and `forRangeDown` (descending) exist so that vanilla Shor's
`Circ.toGate ≡ repo Gate` capstone (`Equiv.modMulMCP_toGate`) is a TERM equality rather than a
semantic one.  The Gidney programs below use only `forRange`, so these checks are what pin the
OTHER two arms of every function that matches on `Circ` — added with the 2026-07-25 language
merge, which is when `toGate?` / `reverse` / `runAt` / `instantiate` first grew them. -/

private def loopCell : Circ := X (add (v "q") (v "k"))
private def loopEnv : VarEnv := [("q", 0)]

#guard chk! "forRange lowers ACCUMULATE: ((I;c₀);c₁);c₂"
  (Circ.toGate? loopEnv [] (forRange "k" n0 (lit 3) loopCell)
     == some (.seq (.seq (.seq .I (.X 0)) (.X 1)) (.X 2)))

#guard chk! "forRangeH lowers HEAD-FIRST: c₀;(c₁;(c₂;I))"
  (Circ.toGate? loopEnv [] (Circ.forRangeH "k" n0 (lit 3) loopCell)
     == some (.seq (.X 0) (.seq (.X 1) (.seq (.X 2) .I))))

#guard chk! "forRangeDown lowers DESCENDING accumulate: ((I;c₂);c₁);c₀"
  (Circ.toGate? loopEnv [] (Circ.forRangeDown "k" (lit 3) loopCell)
     == some (.seq (.seq (.seq .I (.X 2)) (.X 1)) (.X 0)))

-- the sound (Option) lowering and the total one agree wherever the total one is meaningful
#guard chk! "toGate? = some toGate on all three loop forms"
  ([ forRange "k" n0 (lit 4) loopCell
   , Circ.forRangeH "k" n0 (lit 4) loopCell
   , Circ.forRangeDown "k" (lit 4) loopCell ].all
     (fun c => Circ.toGate? loopEnv [] c == some (Circ.toGate loopEnv c)))

-- the three forms are dynamically identical (they differ only in the `seq` tree)
#guard chk! "forRange / forRangeH / forRangeDown act identically on basis states"
  ((List.range 16).all (fun x =>
     let a := (forRange "k" n0 (lit 4) loopCell).runOn loopEnv [] 4 x
     let b := (Circ.forRangeH "k" n0 (lit 4) loopCell).runOn loopEnv [] 4 x
     let c := (Circ.forRangeDown "k" (lit 4) loopCell).runOn loopEnv [] 4 x
     a == b && b == c))

-- reversing a DESCENDING loop needs no index mirroring at all — that is the payoff of keeping it
#guard chk! "reverse (forRangeDown v hi b) = forRange v 0 hi (reverse b), no mirrored index"
  (Circ.reverse (Circ.forRangeDown "k" (lit 3) loopCell)
     == Circ.forRange "k" n0 (lit 3) (Circ.reverse loopCell))

-- `inv` really inverts each loop form: instantiate inlines FIRST, then reverses, so the cells
-- come out in the opposite order and the `seq` tree is the mirror of the forward one.
#guard chk! "inv (forRange) emits cells 2,1,0 in the mirrored (head-first) tree"
  (Circ.toGate? loopEnv [] (Circ.instantiate [] [] 20 loopEnv
      (Circ.inv (forRange "k" n0 (lit 3) loopCell)))
     == some (.seq (.X 2) (.seq (.X 1) (.seq (.X 0) .I))))

#guard chk! "inv (forRangeH) emits cells 2,1,0 in the mirrored (accumulate) tree"
  (Circ.toGate? loopEnv [] (Circ.instantiate [] [] 20 loopEnv
      (Circ.inv (Circ.forRangeH "k" n0 (lit 3) loopCell)))
     == some (.seq (.seq (.seq .I (.X 2)) (.X 1)) (.X 0)))

#guard chk! "inv (forRangeDown) emits cells 0,1,2 — the ASCENDING order, as it must"
  (Circ.toGate? loopEnv [] (Circ.instantiate [] [] 20 loopEnv
      (Circ.inv (Circ.forRangeDown "k" (lit 3) loopCell)))
     == some (.seq (.X 0) (.seq (.X 1) (.seq (.X 2) .I))))

-- `instantiate` unrolls each form into the matching `seq` tree
#guard chk! "instantiate unrolls forRangeH head-first and forRangeDown descending"
  (Circ.instantiate [] [] 20 loopEnv (Circ.forRangeH "k" n0 (lit 2) loopCell)
     == (X (lit 0) ⨾ (X (lit 1) ⨾ skip))
   && Circ.instantiate [] [] 20 loopEnv (Circ.forRangeDown "k" (lit 2) loopCell)
     == ((skip ⨾ X (lit 1)) ⨾ X (lit 0)))

-- C11 VARIABLE CAPTURE (regression).  The caller binds "j" and passes `j` as an argument; the
-- callee ALSO binds "j".  Naive substitution lets the inner binder capture the caller's `j`, so
-- every iteration would target the same wire.  `instantiate` resolves arguments to literals
-- before substituting, so the three iterations must hit three DIFFERENT wires.
-- Found by the weld: capture silently made every window of Gidney-2025's loop1 read window 0's
-- lookup table — which no gate COUNT would have revealed.
#guard
  let genv : GadgetEnv :=
    [ { name := "inner", params := ["t"]
      , body := forRange "j" (lit 0) (lit 1) (X (var "t")) } ]
  let prog := forRange "j" (lit 0) (lit 3) (Circ.call "inner" [var "j"])
  chk! "C11 no variable capture: caller's binder survives a callee binding the same name"
    ((Circ.instantiate genv [] 50 [] prog).runOn [] [] 3 0 == [true, true, true])

-- reverse: involution, and a genuine inverse on the fragment where it claims to be one.
#guard
  let g := inst gidneyGadgets arrs [] (gc "gidneyForward" [lit 16])
  let gr := Circ.reverse g
  let ok := (List.range 200).all (fun t =>
    let x := (List.range (t+1)).foldl (fun s _ => (1664525 * s + 1013904223) % 4294967296) 20260724
    let s0 : St := { q := (List.range 50).foldl (fun a i => a.push (Nat.testBit x i)) #[], c := #[] }
    let s1 := gr.runAt [] arrs 0 (g.runAt [] arrs 0 s0)
    (List.range 50).all (fun i => rd s1.q i == rd s0.q i))
  chk! s!"reverse ∘ compute = id (FUZZ 200 inputs, n=16, 50 wires); reverseOk={g.reverseOk}" ok

/-! ## §5b. THE COSET PREP: a real circuit, and what it costs

The repo's `cosetStatePrep` routes `npar_H cm` through `permGate`, i.e. Mathlib's generic
`Equiv.Perm.swapFactors` decomposition of a permutation of `Fin (2^(cm+rest))`.  That is up to
`2^(cm+rest) - 1` transpositions, it is `noncomputable`, and nothing in the repo counts it.
Written as an actual circuit the same state costs a polynomial number of gates. -/

-- ADVISORY (`#eval`, not `#guard`): these two print a cost VECTOR, they assert no pass/fail
-- predicate, so there is nothing for `#guard` to decide.  Every check that IS a `Bool` above
-- is a build-failing `#guard`.
#eval
  let bits := 12; let cm := 4; let N := 15; let Ninv := 3823; let k := 7
  let c := costOf [("bits",bits),("cm",cm),("N",N),("Ninv",Ninv),("k",k),
                   ("regBase",0),("accBase",20),("addBase",40)]
            (gc "cosetPrepFromZero"
               [v "bits", v "cm", v "N", v "Ninv", v "k", v "regBase", v "accBase", v "addBase"])
  s!"  [prep] bits=12 cm=4: t={c.t} (Toffoli={c.t/7}) cliff={c.cliff} H={cm} " ++
  s!"vs the repo's permGate bound of 2^(cm+rest)-1 transpositions"

#eval
  let bits := 20; let cm := 6; let N := 15; let Ninv := 978671; let k := 7
  let c := costOf [("bits",bits),("cm",cm),("N",N),("Ninv",Ninv),("k",k),
                   ("regBase",0),("accBase",30),("addBase",60)]
            (gc "cosetPrepFromZero"
               [v "bits", v "cm", v "N", v "Ninv", v "k", v "regBase", v "accBase", v "addBase"])
  s!"  [prep] bits=20 cm=6: t={c.t} (Toffoli={c.t/7}) cliff={c.cliff}  -- grows as O(bits^2)"

-- The prep is a real, call-free, basis-meaningful circuit (H aside).
#guard chk! "cosetPrepFromZero instantiates to a call-free concrete circuit"
  (Circ.noCall (inst gidneyGadgets arrs
     [("bits",12),("cm",4),("N",15),("Ninv",3823),("k",7),
      ("regBase",0),("accBase",20),("addBase",40)]
     (gc "cosetPrepFromZero"
        [v "bits", v "cm", v "N", v "Ninv", v "k", v "regBase", v "accBase", v "addBase"])))

-- Numerical check of the ARITHMETIC core (the multiply-add, with the H's dropped): starting
-- from |j> in the register, the in-place multiply leaves |j*N mod 2^bits> and then +k.
#guard
  let bits := 8; let N := 15; let Ninv := 239   -- 15 * 239 = 3585 = 14*256 + 1
  let k := 7
  let nq := 3 * bits + 2 + 200
  let prog := inst gidneyGadgets arrs
     [("bits",bits),("c",N),("cinv",Ninv),("regBase",0),("accBase",20),("addBase",120),
      ("k",k)]
     (gc "mulInPlaceConst" [v "bits", v "c", v "cinv", v "regBase", v "accBase", v "addBase"]
       ⨾ gc "addConstInto" [v "bits", v "k", v "regBase", v "addBase"])
  let bad := (List.range 40).filter (fun j =>
    let out := prog.runOn [] arrs nq j
    let got := (List.range bits).foldl (fun acc i =>
      acc + (if (out[i]?).getD false then 2 ^ i else 0)) 0
    got != (k + j * N) % 2 ^ bits)
  chk! s!"FUZZ 40 values: prep arithmetic gives k + j*N mod 2^8 ({bad.length} mismatches)"
    bad.isEmpty

/-! ## §6. Rendered -/

-- ADVISORY (`#eval`, not `#guard`): rendering, not checking -- these print the programs for a
-- human reader and have no boolean outcome to enforce.
#eval IO.println ("\n════ GE2021 (Ekera-Hastad) ════\n" ++ Circ.prettyG gidneyGadgets ge2021Program)
#eval IO.println ("
════ Gidney 2025 — the per-prime body ════
" ++
  (match gidneyGadgets.find? (fun d => d.name == "perPrimeBody") with
   | some d => Circ.prettyG gidneyGadgets d.body
   | none   => "(not found)"))

#eval IO.println ("\n════ Gidney 2025 (CFS/RNS) ════\n" ++ Circ.prettyG gidneyGadgets gidney2025Program)
#eval IO.println ("\n════ scIQFT — the ex-`prim`, now a real circuit ════\n"
  ++ Circ.pretty (inst gidneyGadgets arrs [] (gc "scIQFT" [lit 0, lit 3, lit 0])))

end FormalRV.Shor.Program.GidneyPrograms
