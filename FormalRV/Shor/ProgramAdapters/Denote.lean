/-
  FormalRV.Shor.ProgramAdapters.Denote — the FROZEN PROGRAM's top-level denotation.

  `ShorFull.shorProgram : Circ` is the frozen top-level Shor program; `SpecTransplant`
  proves the success bound `≥ κ/(log₂ N)⁴` about the ORACLE FAMILY `astModMulFamily`.
  Those two were, until this file, semantically disconnected: `astShorProgram_correct`
  never mentions `shorProgram`, and `Circ.applyNat` gives `prim` the identity
  (LANGUAGE_FINDINGS.md D5), so `npar_H` / `QFTinv` / `measure_phase` carried no meaning.

  This file supplies the missing link: a top-level denotation

      denoteShorProgram : ShorCfg → Circ → Option ℝ

  that READS a program. It structurally matches the argument against the Shor skeleton
  (`npar_H` ; `for j in 0..<m` of a controlled, register-embedded `modMulMCP` call ;
  `QFTinv` ; `measure_phase`), EXTRACTS the call's argument expressions from the loop body,
  evaluates them in the configuration environment, and returns the repo's
  `probability_of_success` at the family built from those extracted arguments.
  Any program that does not match denotes `none`.

  ────────────────────────────────────────────────────────────────────────────────────
  WHAT IS PROVEN vs. WHAT IS INTERPRETED BY FIAT  (read this before quoting the capstone)
  ────────────────────────────────────────────────────────────────────────────────────
  PROVEN (kernel-clean, elsewhere in the repo, and merely transported here):
    * the ARITHMETIC. `Equiv.modMulMCP_toGate` proves `Circ.toGate [] (cModMulMCP …)` is
      *the same `Gate` term* as the repo's verified `modmult_MCP_gate`, and
      `SpecTransplant.astShorProgram_correct(_wt)` restates the SQIR success bound over
      the family that term generates. Nothing about that is re-derived here.

  INTERPRETED BY FIAT (this file's assumptions — NOT verified):
    A1. `prim "npar_H" [m]`, `prim "QFTinv" [m]`, `prim "measure_phase" [m]` are
        UNINTERPRETED NAMES in `Circ`. This denotation ASSUMES that the skeleton
        `npar_H ; controlled-powers ; QFTinv ; measure_phase` is realised by the repo's
        `SQIRPort.QPE_var_lsb` followed by the Born-rule sum — i.e. exactly the content of
        `Shor_final_state` / `probability_of_success`
        (`QuantumPrimitives.lean:157` states that correspondence in a docstring, and this
        file matches the syntax against it; it is a syntactic match plus an interpretation,
        NOT a verified compilation). The skeleton has NOT been verified.
    A2. The `for j in 0..<m` loop with exponent `m-1-j` is matched syntactically and
        interpreted through `QPE_var_lsb`'s own `revIndex m j = m-1-j` pre-reversal, so
        family index `i` carries exponent `2^i`. The re-indexing is checked against the
        program text (a program with exponent `j`, or with any other exponent shape,
        denotes `none`) but the semantics of "controlled powers" is again `QPE_var_lsb`'s
        by fiat, per A1.
    A3. The gadget NAME `"modMulMCP"` appearing in the program is interpreted as the AST
        gadget `Equiv.cModMulMCP`. That link is anchored, not assumed, at concrete
        instances by the `decide`-checked examples at the end of `Equiv.lean`
        (`Circ.expand shorGadgets 16 (.call "modMulMCP" [2,3,2,2]) = cModMulMCP 2 3 2 2`,
        likewise at `bits = 3`); PARAMETRICALLY in `bits` it remains an interpretation.
    A4. `r` (the order) is not a program parameter — it comes from the configuration, as it
        must: it is a property of `(a, N)`, not a piece of syntax.

  So the honest one-line claim is: **the arithmetic is verified end-to-end, and the QPE
  skeleton is matched syntactically and interpreted by fiat into the repo's QPE.**

  WHY AN `Option`-MATCHER. A `Prop`-valued relation `MatchesSkeleton p s` would need a
  separate inversion proof and, being non-executable, could not be guarded at build time.
  The matcher here is a total computable function, so the non-vacuity guards at the bottom
  of this file (mangled programs denote `none`; the skeleton's extracted arguments change
  when the program text changes) are checked by the KERNEL on every build. That is the
  property that makes the capstone non-trivial.
-/
import FormalRV.Shor.ProgramAdapters.SpecTransplant
import FormalRV.Shor.Program.ShorFull

namespace FormalRV.Shor.ProgramAdapters.Denote


-- These modules previously LIVED in `FormalRV.Shor.Program`, so the frozen layer's names
-- (`shorProgram`, `shorGadgets`, `revIdx`, …) resolved by namespace.  They are adapters and
-- now live in `ProgramAdapters`; the frozen names must therefore be opened explicitly.
open FormalRV.Shor.Program
open FormalRV.SQIRPort FormalRV.Arithmetic FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.SpecTransplant
open GExpr Circ

/-! ## 1. Configuration: the values the program's free parameters take. -/

/-- The environment a Shor program is denoted in: the values of its free parameters, plus the
    order `r` of `a` mod `N` (see assumption A4 — `r` is not syntax). -/
structure ShorCfg where
  /-- The base whose order is being found. -/
  a    : Nat
  /-- A modular inverse of `a` (the in-place multiplier needs it). -/
  ainv : Nat
  /-- The order of `a` mod `N` (NOT a program parameter). -/
  r    : Nat
  /-- The modulus. -/
  N    : Nat
  /-- Precision-register width. -/
  m    : Nat
  /-- Data-register width. -/
  bits : Nat
deriving Repr, DecidableEq

/-- The parameter environment the program's index expressions are evaluated in. -/
def ShorCfg.env (cfg : ShorCfg) : List (String × Nat) :=
  [("m", cfg.m), ("bits", cfg.bits), ("N", cfg.N), ("a", cfg.a), ("ainv", cfg.ainv)]

/-! ## 2. The structural matcher. -/

/-- What a matching program yields: the two binder names it uses, and the four ARGUMENT
    EXPRESSIONS its `modMulMCP` call is applied to (data width, modulus, multiplier base,
    inverse base). Everything the denotation needs is read out of the program text. -/
structure ShorSkeleton where
  /-- Name of the precision-width parameter (`"m"` in the frozen program). -/
  mVar  : String
  /-- Name of the loop binder (`"j"` in the frozen program). -/
  jVar  : String
  /-- The data-width argument expression. -/
  bitsE : GExpr
  /-- The modulus argument expression. -/
  NE    : GExpr
  /-- The BASE of the multiplier argument (the `a` in `a^(2^(m-1-j)) mod N`). -/
  aE    : GExpr
  /-- The BASE of the inverse-multiplier argument. -/
  ainvE : GExpr
deriving Repr, DecidableEq

/-- **The skeleton matcher.** Succeeds exactly on programs of the shape

        prim "npar_H" [var m]
      ⨾ forRange j (lit 0) (var m)
          (ctrl (var j) (embed (var m)
             (call "modMulMCP" [bitsE, NE,
                mod (pow aE    (pow (lit 2) (sub (sub (var m) (lit 1)) (var j)))) NE,
                mod (pow ainvE (pow (lit 2) (sub (sub (var m) (lit 1)) (var j)))) NE])))
      ⨾ prim "QFTinv" [var m]
      ⨾ prim "measure_phase" [var m]

    and returns the argument expressions. Every occurrence of the precision variable must be
    the SAME name, the loop binder must be the one the exponent uses, the exponent must be
    LSB-first `m-1-j` (assumption A2), and all three moduli must be the same expression.
    Anything else — a missing stage, a permuted stage, an MSB-first exponent, a different
    gadget name, a non-zero loop start — returns `none`. -/
def matchShorProgram : Circ → Option ShorSkeleton
  | .seq (.prim "npar_H" [.var mv0])
      (.seq
        (.forRange jv (.lit 0) (.var mv1)
          (.ctrl (.var jv1)
            (.embed (.var mv2)
              (.call "modMulMCP"
                [ bitsE, nE
                , .mod (.pow aE
                    (.pow (.lit 2) (.sub (.sub (.var mv3) (.lit 1)) (.var jv2)))) nEa
                , .mod (.pow ainvE
                    (.pow (.lit 2) (.sub (.sub (.var mv4) (.lit 1)) (.var jv3)))) nEb ] _))))
        (.seq (.prim "QFTinv" [.var mv5]) (.prim "measure_phase" [.var mv6]))) =>
      if mv0 = mv1 ∧ mv1 = mv2 ∧ mv2 = mv3 ∧ mv3 = mv4 ∧ mv4 = mv5 ∧ mv5 = mv6 ∧
         jv = jv1 ∧ jv1 = jv2 ∧ jv2 = jv3 ∧ nE = nEa ∧ nEa = nEb then
        some { mVar := mv0, jVar := jv, bitsE := bitsE, NE := nE, aE := aE, ainvE := ainvE }
      else none
  | _ => none

/-! ## 3. The denotation. -/

/-- **THE TOP-LEVEL DENOTATION.** `denoteShorProgram cfg p` is the Shor success probability
    OF THE PROGRAM TEXT `p`: it matches `p` against the skeleton, evaluates the argument
    expressions it finds THERE in `cfg`'s environment, and returns the repo's
    `probability_of_success` at the AST oracle family those arguments generate.

    Note what is read from `p` and what from `cfg`: the base `a`, the modulus `N`, the data
    width `bits` and the precision width `m` are all the PROGRAM's expressions evaluated in
    `cfg.env`; only the order `r` comes straight from `cfg` (A4). Editing the program text
    therefore changes — or invalidates — this number.

    The interpretation of the three `prim` stages is assumption A1: `probability_of_success`
    unfolds to `QPE_var_lsb` on `|0…0⟩|1⟩|0…0⟩` followed by the Born-rule sum, which is what
    `npar_H ; controlled-powers ; QFTinv ; measure_phase` is DECLARED to mean. -/
noncomputable def denoteShorProgram (cfg : ShorCfg) (p : Circ) : Option ℝ :=
  match matchShorProgram p with
  | none   => none
  | some s =>
      some (probability_of_success
              (s.aE.eval cfg.env)                     -- the base, read off the program
              cfg.r                                   -- the order (A4: not syntax)
              (s.NE.eval cfg.env)                     -- the modulus, read off the program
              ((GExpr.var s.mVar).eval cfg.env)       -- precision width, read off the program
              (s.bitsE.eval cfg.env)                  -- data width, read off the program
              (sqir_modmult_rev_anc (s.bitsE.eval cfg.env))
              (astModMulFamily (s.aE.eval cfg.env) (s.ainvE.eval cfg.env)
                 (s.NE.eval cfg.env) (s.bitsE.eval cfg.env)))

/-- The frozen program matches, and the arguments extracted from it are exactly its own
    parameter names. (`rfl`: the matcher computes.) -/
theorem matchShorProgram_shorProgram :
    matchShorProgram shorProgram
      = some { mVar := "m", jVar := "j", bitsE := var "bits", NE := var "N"
             , aE := var "a", ainvE := var "ainv" } := rfl

/-- **THE LINK — the frozen syntax denotes the existing semantics.**

    The denotation of `shorProgram` is exactly the quantity
    `SpecTransplant.astShorProgram_correct` bounds. Proved by `rfl`: the matcher runs on the
    frozen term, the extracted expressions evaluate in `cfg.env`, and what comes out is the
    existing statement — no bridge lemma, no re-proof. -/
theorem denote_shorProgram_eq (cfg : ShorCfg) :
    denoteShorProgram cfg shorProgram
      = some (probability_of_success cfg.a cfg.r cfg.N cfg.m cfg.bits
                (sqir_modmult_rev_anc cfg.bits)
                (astModMulFamily cfg.a cfg.ainv cfg.N cfg.bits)) := rfl

/-! ## 4. The capstone, about the frozen program. -/

/-- **CAPSTONE — vanilla Shor's success bound, stated about the FROZEN PROGRAM.**

    The program `shorProgram` DENOTES a probability, and that probability is `≥ κ/(log₂ N)⁴`.
    The bound is now attached to the program text: `denoteShorProgram cfg shorProgram` is a
    function of `shorProgram`, so it cannot be satisfied by a different program (see the
    guards in §5).

    Proof: rewrite with `denote_shorProgram_eq` and apply the EXISTING
    `SpecTransplant.astShorProgram_correct_wt`. Nothing is re-proved. -/
theorem shorProgram_succeeds (cfg : ShorCfg)
    (h_basic : BasicSetting cfg.a cfg.r cfg.N cfg.m cfg.bits)
    (hbits : 1 ≤ cfg.bits) (hN2 : 2 ≤ cfg.N)
    (hNb : cfg.N ≤ 2 ^ cfg.bits) (hN2b : 2 * cfg.N ≤ 2 ^ cfg.bits)
    (h_inv : cfg.a * cfg.ainv % cfg.N = 1) :
    ∃ p : ℝ, denoteShorProgram cfg shorProgram = some p
             ∧ p ≥ κ / (Nat.log2 cfg.N : ℝ) ^ 4 :=
  ⟨_, denote_shorProgram_eq cfg,
    astShorProgram_correct_wt cfg.a cfg.ainv cfg.r cfg.N cfg.m cfg.bits
      h_basic hbits hN2 hNb hN2b h_inv⟩

/-- The same capstone with the oracle well-typedness hypothesis left open (the exact
    hypothesis set of `astShorProgram_correct`), for callers that supply it themselves. -/
theorem shorProgram_succeeds_of_wt (cfg : ShorCfg)
    (h_basic : BasicSetting cfg.a cfg.r cfg.N cfg.m cfg.bits)
    (hbits : 1 ≤ cfg.bits) (hN2 : 2 ≤ cfg.N)
    (hNb : cfg.N ≤ 2 ^ cfg.bits) (hN2b : 2 * cfg.N ≤ 2 ^ cfg.bits)
    (h_inv : cfg.a * cfg.ainv % cfg.N = 1)
    (h_wt : ∀ i, i < cfg.m →
      uc_well_typed (astModMulFamily cfg.a cfg.ainv cfg.N cfg.bits i)) :
    ∃ p : ℝ, denoteShorProgram cfg shorProgram = some p
             ∧ p ≥ κ / (Nat.log2 cfg.N : ℝ) ^ 4 :=
  ⟨_, denote_shorProgram_eq cfg,
    astShorProgram_correct cfg.a cfg.ainv cfg.r cfg.N cfg.m cfg.bits
      h_basic hbits hN2 hNb hN2b h_inv h_wt⟩

/-! ## 5. NON-VACUITY GUARDS — the denotation is a function of the program TEXT.

If the matcher were trivially total, §4 would say nothing. These `#guard`s (kernel-checked
every build) show it rejects mangled programs, and the `rfl` theorems show that a program
which differs only in its ARGUMENTS denotes a different probability. -/

-- The frozen program is denotable.
#guard (matchShorProgram shorProgram).isSome

-- A mangled program (the whole controlled-powers loop deleted) denotes NOTHING.
/-- The QPE skeleton with the oracle loop removed. -/
def progNoLoop : Circ :=
  prim "npar_H" [var "m"] ⨾ prim "QFTinv" [var "m"] ⨾ prim "measure_phase" [var "m"]

#guard (matchShorProgram progNoLoop).isNone
theorem denote_progNoLoop (cfg : ShorCfg) : denoteShorProgram cfg progNoLoop = none := rfl

/-- The measurement stage dropped. -/
def progNoMeasure : Circ :=
  prim "npar_H" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m")
        (ctrl (var "j")
          (Circ.embed (var "m")
            (call "modMulMCP"
              [ var "bits", var "N"
              , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
              , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))
    ⨾ prim "QFTinv" [var "m"]

#guard (matchShorProgram progNoMeasure).isNone
theorem denote_progNoMeasure (cfg : ShorCfg) : denoteShorProgram cfg progNoMeasure = none := rfl

/-- MSB-first exponent `2^j` instead of the LSB-first `2^(m-1-j)` (assumption A2's syntactic
    side condition): rejected. -/
def progMSBExponent : Circ :=
  prim "npar_H" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m")
        (ctrl (var "j")
          (Circ.embed (var "m")
            (call "modMulMCP"
              [ var "bits", var "N"
              , mod (pow (var "a")    (pow (lit 2) (var "j"))) (var "N")
              , mod (pow (var "ainv") (pow (lit 2) (var "j"))) (var "N") ] MapExpr.idM)))
    ⨾ prim "QFTinv" [var "m"]
    ⨾ prim "measure_phase" [var "m"]

#guard (matchShorProgram progMSBExponent).isNone
theorem denote_progMSBExponent (cfg : ShorCfg) :
    denoteShorProgram cfg progMSBExponent = none := rfl

/-- A different gadget is called: rejected (assumption A3's syntactic side condition). -/
def progWrongGadget : Circ :=
  prim "npar_H" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m")
        (ctrl (var "j")
          (Circ.embed (var "m")
            (call "modAddMCP"
              [ var "bits", var "N"
              , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
              , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))
    ⨾ prim "QFTinv" [var "m"]
    ⨾ prim "measure_phase" [var "m"]

#guard (matchShorProgram progWrongGadget).isNone

/-- The oracle is not controlled by the phase qubit: rejected. -/
def progUncontrolled : Circ :=
  prim "npar_H" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m")
        (Circ.embed (var "m")
          (call "modMulMCP"
            [ var "bits", var "N"
            , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
            , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM))
    ⨾ prim "QFTinv" [var "m"]
    ⨾ prim "measure_phase" [var "m"]

#guard (matchShorProgram progUncontrolled).isNone

/-- The oracle is not embedded above the precision register: rejected. -/
def progNoEmbed : Circ :=
  prim "npar_H" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m")
        (ctrl (var "j")
          (call "modMulMCP"
            [ var "bits", var "N"
            , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
            , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM))
    ⨾ prim "QFTinv" [var "m"]
    ⨾ prim "measure_phase" [var "m"]

#guard (matchShorProgram progNoEmbed).isNone

-- The Hadamard layer replaced by another primitive: rejected.
#guard (matchShorProgram (prim "npar_X" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m")
        (ctrl (var "j")
          (Circ.embed (var "m")
            (call "modMulMCP"
              [ var "bits", var "N"
              , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
              , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))
    ⨾ prim "QFTinv" [var "m"]
    ⨾ prim "measure_phase" [var "m"])).isNone

/-! ### Argument sensitivity: a program that MATCHES but differs in its arguments denotes a
DIFFERENT number (so the matcher is not throwing the arguments away). -/

/-- `a` and `ainv` exchanged in the program text — still a legal Shor-shaped program. -/
def progSwapped : Circ :=
  prim "npar_H" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m")
        (ctrl (var "j")
          (Circ.embed (var "m")
            (call "modMulMCP"
              [ var "bits", var "N"
              , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N")
              , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))
    ⨾ prim "QFTinv" [var "m"]
    ⨾ prim "measure_phase" [var "m"]

#guard matchShorProgram progSwapped ≠ matchShorProgram shorProgram

/-- …and it denotes the success probability of the SWAPPED family — a different real number
    expression, with `cfg.ainv` in the base position. The bound of §4 is NOT available for it. -/
theorem denote_progSwapped (cfg : ShorCfg) :
    denoteShorProgram cfg progSwapped
      = some (probability_of_success cfg.ainv cfg.r cfg.N cfg.m cfg.bits
                (sqir_modmult_rev_anc cfg.bits)
                (astModMulFamily cfg.ainv cfg.a cfg.N cfg.bits)) := rfl

/-- The data-width argument changed from `bits` to `m` in the program text: the denotation
    follows the TEXT (the family is now built at width `cfg.m`), which is the whole point. -/
def progWidthM : Circ :=
  prim "npar_H" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m")
        (ctrl (var "j")
          (Circ.embed (var "m")
            (call "modMulMCP"
              [ var "m", var "N"
              , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
              , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))
    ⨾ prim "QFTinv" [var "m"]
    ⨾ prim "measure_phase" [var "m"]

theorem denote_progWidthM (cfg : ShorCfg) :
    denoteShorProgram cfg progWidthM
      = some (probability_of_success cfg.a cfg.r cfg.N cfg.m cfg.m
                (sqir_modmult_rev_anc cfg.m)
                (astModMulFamily cfg.a cfg.ainv cfg.N cfg.m)) := rfl

end FormalRV.Shor.ProgramAdapters.Denote

-- Axiom-cleanliness gate: the frozen-program denotation and its capstone add NO axioms.
#verify_clean FormalRV.Shor.ProgramAdapters.Denote.matchShorProgram_shorProgram
#verify_clean FormalRV.Shor.ProgramAdapters.Denote.denote_shorProgram_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Denote.shorProgram_succeeds
#verify_clean FormalRV.Shor.ProgramAdapters.Denote.shorProgram_succeeds_of_wt
#verify_clean FormalRV.Shor.ProgramAdapters.Denote.denote_progNoLoop
#verify_clean FormalRV.Shor.ProgramAdapters.Denote.denote_progSwapped
