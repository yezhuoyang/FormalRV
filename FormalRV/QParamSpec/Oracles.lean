/-
  FormalRV.QParamSpec.Oracles — EVERY ORACLE, EXPLICITLY DEFINED AS A PARAMETRIC CIRCUIT.
  ═══════════════════════════════════════════════════════════════════════════
  ⚠ NO `prim` ANYWHERE IN THE EXERCISE SUITE.  Every name a program calls is defined here, in the
  language itself, as a `Circ` parametric in its inputs.  This is not tidiness: `Circ.toBaseCom`
  REFUSES `.prim` (GateLangLower.lean:151) and `Circ.toGate` sends it to the identity, so a program
  containing an uninterpreted primitive cannot travel the canonical proof path at all.  Defining the
  oracles ELIMINATES that gap rather than working around it.

  ⚠⚠ CONSEQUENCE FOR §5: the repo's frozen `shorProgram` (ShorFull.lean:33) uses THREE prims —
  `npar_H`, `QFTinv`, `measure_phase` — whose meaning lives in a name→definition dictionary, not in
  a circuit.  `FormalRV.QParamSpec.Programs.shor` is therefore NOT that term: it is the same algorithm with the
  three primitives REPLACED BY THEIR DEFINITIONS.  A sibling, deliberately, and the exercise says so
  rather than pretending to prove things about the frozen object.

  The secret data (DJ's `a`, Grover's `s`) are PARAMETERS, resolved at elaboration by `GPred.testBit`
  — the compile-time branch.  So one gadget covers the whole family of oracles, and the spec's `W`
  quantifies over the parameter instead of over an opaque environment.
-/
import FormalRV.QParam.GateLang

namespace FormalRV.QParamSpec.Oracles

open FormalRV.Shor.Program.GateLang
open GExpr Circ

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- ⚠ NOT `private`: a spec file must be able to name these in a `simp` set, and a
-- `private def` in another module cannot be named at all.  Same fix as Programs.lean.
def v (s : String) : GExpr := var s
/-- A gadget call AT THE IDENTITY PLACEMENT.  Construction-only abbreviation (it never appears
    in a pattern, so it cannot silently narrow one); the placement is written out, not defaulted. -/
def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
def n0 : GExpr := lit 0
def n1 : GExpr := lit 1
def n2 : GExpr := lit 2
def n3 : GExpr := lit 3

/-- **THE EXERCISE GADGET LIBRARY.**  Every oracle and helper the five programs call. -/
def exerciseGadgets : GadgetEnv :=
    -- ── helpers ────────────────────────────────────────────────────────────────
    -- `Circ` has no SWAP constructor; a swap is three CNOTs.  Needed for the QFT's bit reversal.
  [ { name := "swapW", params := ["a","b"]
    , doc := "SWAP(a,b) = CX a b ⨾ CX b a ⨾ CX a b — `Circ` has no swap constructor"
    , body := Circ.CX (v "a") (v "b") ⨾ Circ.CX (v "b") (v "a") ⨾ Circ.CX (v "a") (v "b") }

    -- The AND chain: anc₀ = x₀∧x₁, anc_j = anc_{j−1} ∧ x_{j+1}.  Uncomputed by `inv` at the call
    -- site, which is what returns the ancillas to |0⟩ (spec A).
  , { name := "andChain", params := ["n","anc"]
    , doc := "conjunction of wires [0,n−1) into ancillas [anc, anc+n−2)"
    , body := Circ.CCX n0 n1 (v "anc")
              ⨾ forRange "j" n1 (sub (v "n") n2)
                  (Circ.CCX (add (v "j") n1)
                            (sub (add (v "anc") (v "j")) n1)
                            (add (v "anc") (v "j"))) }

    -- (n−1)-controlled Z on wires [0,n).  THE POINT: multi-control is a GADGET, not a primitive.
    -- The compile-time `ite` collapses the n = 2 edge to a bare CZ, so no chain exists there.
  , { name := "mcz", params := ["n","anc"]
    , doc := "(n−1)-controlled Z on [0,n) — CCX chains + ancillas, uncomputed by a REVERSED call"
    , body := Circ.ite (GPred.nonzero (sub (v "n") n2))
                ( gc "andChain" [v "n", v "anc"]
                  ⨾ Circ.ctrl (sub (add (v "anc") (v "n")) n3) (Circ.Z (sub (v "n") n1))
                  ⨾ Circ.callRev "andChain" [v "n", v "anc"] MapExpr.idM )
                (Circ.CZ n0 n1) }

    -- ── §1 Deutsch–Jozsa oracle ────────────────────────────────────────────────
    -- ★ ONE PARAMETRIC GADGET FOR THE WHOLE PROMISE CLASS.  f_a(x) = a·x mod 2, realised by a CNOT
    -- from input i onto the target exactly where bit i of `a` is set (`testBit`, resolved at
    -- ELABORATION).  Then:  a = 0 ⟹ f ≡ 0, CONSTANT;  a ≠ 0 ⟹ f is BALANCED (a linear functional
    -- on F₂ⁿ is either zero or exactly 2-to-1).  So the spec's W is a condition on a NUMBER, not on
    -- an opaque environment — and the two N witnesses are a = 0 and a = 1.
  , { name := "djOracle", params := ["n","a"]
    , doc := "phase oracle for f_a(x) = a·x mod 2 — constant iff a = 0, balanced iff a ≠ 0"
    , body := forRange "i" n0 (v "n")
                (Circ.ite (GPred.testBit (v "a") (v "i"))
                   (Circ.CX (v "i") (v "n")) Circ.skip) }

    -- ── §2 Grover oracle ───────────────────────────────────────────────────────
    -- Phase flip on the single solution |s⟩: X-mask the zero bits of s, apply the (n−1)-controlled
    -- Z, unmask.  `testBit s i` is a COMPILE-TIME branch, so the mask is fixed at elaboration.
  , { name := "groverOracle", params := ["n","s","anc"]
    , doc := "U_s|x⟩ = (−1)^[x=s]|x⟩ — X-mask, multi-controlled Z, unmask"
    , body := forRange "i" n0 (v "n")
                (Circ.ite (GPred.testBit (v "s") (v "i")) Circ.skip (Circ.X (v "i")))
              ⨾ gc "mcz" [v "n", v "anc"]
              ⨾ forRange "i" n0 (v "n")
                  (Circ.ite (GPred.testBit (v "s") (v "i")) Circ.skip (Circ.X (v "i"))) }

    -- ── §5 the three vanilla-Shor primitives, now DEFINED ──────────────────────
  , { name := "nparH", params := ["n","base"]
    , doc := "H on every wire of [base, base+n) — the frozen program's `prim npar_H`, defined"
    , body := forRange "i" n0 (v "n") (Circ.H (add (v "base") (v "i"))) }

    -- The INVERSE QFT, textbook, on [base, base+n), followed by the bit reversal.
    -- ⚠ The language's `Rz q k` carries angle −π/2^k, i.e. −2π/2^(k+1); the inverse QFT is exactly
    -- the NEGATIVE-angle direction, so `cphase` is used directly (no sign gymnastics).  For target
    -- wire i the controls are the earlier wires t < i at angle index (i − t).
    -- ⚠ The bit reversal is EXPLICIT (three CNOTs per swap) because `Circ` has no swap constructor —
    -- and a spec omitting it would be FALSE, as `SPECS.md` §H1 records.
  , { name := "qftInv", params := ["n","base"]
    , doc := "inverse QFT on [base, base+n), INCLUDING the bit reversal"
    , body := forRange "i" n0 (v "n")
                ( forRange "t" n0 (v "i")
                    (Circ.cphase (add (v "base") (v "t"))
                                 (add (v "base") (v "i"))
                                 (sub (v "i") (v "t")))
                  ⨾ Circ.H (add (v "base") (v "i")) )
              ⨾ forRange "i" n0 (div (v "n") n2)
                  (gc "swapW" [ add (v "base") (v "i")
                              , sub (sub (add (v "base") (v "n")) n1) (v "i") ]) }

    -- ★ `cb` IS THE RECORD BASE, and it is a PARAMETER because this is a shared library gadget:
    -- the same entry is inlined into programs of different widths, so it cannot know any one
    -- program's device layout.  Its own slot namespace is 0-based (`c[cb+i]` in the surface reads
    -- as "slot `i` of my register, allocated at `cb`"); the CALLER supplies `cb`.
  , { name := "measurePhase", params := ["n","base","rec","cb"]
    , doc := "measure [base, base+n) into record slots [cb, cb+n) — the frozen `prim measure_phase`"
    , body := forRange "i" n0 (v "n")
                (Circ.mzInto (add (v "base") (v "i")) (add (v "cb") (v "i"))) }
  ]

end FormalRV.QParamSpec.Oracles
