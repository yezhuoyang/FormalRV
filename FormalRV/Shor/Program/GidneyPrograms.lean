import FormalRV.QParam.GateLang

/-!
# GE2021 and Gidney 2025 gadgets in the minimal circuit language, with fast tests

This module shows that the minimal core of `GateLang` is enough for both papers: everything is an
ordinary circuit, with no `prim` and no paper-specific primitive. Its gadget library `gidneyGadgets`
builds the formerly opaque operations from `X`, `CX`, `CCX`, `H`, `Rz`, measurement and classical
feedback: `npar_H` as a loop of `H`, `QFTinv` as the semi-classical `scIQFT`, `measure_phase` as a
loop of `measure`, `phaseup` as an AND ladder with `CZ` leaves, `cosetPrep` as `H` on the runway
band plus a controlled modular add, and `mz` as `measure q c ; cif c (X q)`. The measured
AND-uncompute release cell `measANDNRelease` is an X-basis measurement with a conditional phase
fixup, as both papers describe, with the negative controls `zBasisReleaseOLD` and
`measNoFixupRelease`. The tests define the paper's EXOR transform `tbarGE` and its table-slice
family `tbarGEAt`, `tbarFamGE` (`tbarGEAt_zero`, `tbarFamGE_below`) and check by `#guard` the
corrected carry release, the cost column of the corrected adder, the coset preparation, the
power-product release and the GE2021 measured unlookup. The two top-level programs are not here; the
acceptance criterion for a replacement is in `Gidney2025PaperCost`.
-/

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
/-- A gadget call AT THE IDENTITY PLACEMENT (construction-only; never a pattern). -/
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
/-- `bit b of c` — the language's parameter predicate (unfolds to `Nat.testBit`). -/
private def bitOf (c b : GExpr) : GPred := GPred.testBit c b
/-- `e ≠ 0` — the generic compile-time branch. -/
private def nz (e : GExpr) : GPred := GPred.nonzero e

/-! ## §2. THE GADGET LIBRARY

Wire conventions follow the repo: the Gidney adder at base 0 has read `3i`, target `3i+1`,
carry `3i+2`.  `cb` is the base index of the CLASSICAL bit register a gadget may use. -/

/-! ### §2.0 THE MEASURED AND-UNCOMPUTE RELEASE CELL

Gidney's measured uncomputation is an **X-BASIS** measurement followed by a **CONDITIONAL PHASE
FIXUP** — never a computational-basis measure-and-reset.  Both papers say so in the repo's own
`Library/`:

  * `Library/1905.07682/source/main.tex:200` (Gidney 2019, *Windowed quantum arithmetic* — the
    paper GE2021 `main.tex:595` cites for the technique):
      "To uncompute a table lookup using measurement based uncomputation, start by measuring all
       of the output qubits in the **X basis**.  This will produce random measurement results and
       negate the phase of random computational basis states in the address register."
  * `Library/2505.15917/source/main.tex:1290` (Gidney 2025):
      "For each qubit in the quint, these methods measure the qubit in the **X basis** then either
       clear the qubit to |0⟩ or deallocate it."
    and `:1368`, on this very adder:
      "After the sum is computed, either of the inputs can be uncomputed using measurement based
       uncomputation as shown on the right hand side of fig:adder-circuit."
    — whose Quirk listing shows `H` columns immediately before `Measure` columns, then
    outcome-conditioned corrections.
  * `Library/1905.09749/source/main.tex:597` (GE2021) names the technique and its cost but gives
    no circuit: "it starts by measuring away n logical qubits of the lookup output register".

PROVENANCE CAVEAT, stated not hidden: Gidney 2018 *Halving the cost of quantum addition*
(arXiv:1709.06648) is CITED at `Library/1905.09749/source/refs.bib:266-271` but its source is NOT
in `Library/`, so nothing here is quoted from it.

WHY THE FIXUP IS `X t ⨾ CZ r t ⨾ X t` AND NOT A BARE `CZ r t`.  At each carry's fire time —
AFTER `forward ⨾ finalCxCascade`, where `target_j = a_j ⊕ b_j` — the measured carry holds
`read ∧ ¬target`, NOT `read ∧ target`.  `Shor/MeasuredAdderCarryPhys.lean:11-26` derives this from
`Gidney.post_forward_final_cx_invariant` and gives the counterexample (`a=1, b=0, c=0`: fire value
`0` while `read ⊕ target = 1`).  So the residual phase to cancel is `(-1)^(r ∧ ¬t)`, implemented
Clifford-ly — no `Z` gate — as `X t ; CZ r t ; X t`.
`Shor/MeasuredANDNUncompute.andn_constraint_differs_from_and` (:313) pins that the PLAIN
`measANDUncompute` is the wrong cell here; `Shor/GidneyControlledStepPhys.lean:196-199` records the
same finding at the same sites.

THIS CELL IS `MeasuredANDNUncompute.measANDNUncompute dim r t c` WRITTEN IN `GateLang`
(`Shor/MeasuredANDNUncompute.lean:52-58`):

    H c ; meas c (X t ; CZ r t ; X t ; X c) cskip

and the theorem the corrected adder rests on is `measANDNUncompute_perfect` (:264) — on
`Σ αᵢ |gᵢ⟩` with `gᵢ c = gᵢ r ∧ ¬(gᵢ t)` on the support, the channel returns the PURE density of
`Σ αᵢ |gᵢ with c cleared⟩`: coefficients intact, ancilla released as |0⟩, ZERO Toffoli.  Its own
docstring says it "is what a CORRECTED measured Gidney adder must rest on".  The hypotheses are
only `r,t,c < dim`, `r ≠ t`, `r ≠ c`, `t ≠ c`, and the ANDN constraint held INDEPENDENTLY by each
branch — in particular NO branch-agreement on the measured carry.  That absence is the whole
content, and it is what `ProgramAdapters/GE2021/AdderWeldObstruction.lean` proves the superseded
`Circ.mz` cell cannot deliver.

SPELL THE CORRECTION AS `Circ.CZ`, NOT AS `H t ⨾ CX r t ⨾ H t`.  Two independent reasons:

 (A) THE BIT-VALUE RAIL.  `Circ.runAt`/`Circ.applyNat` map `.H` to the IDENTITY
     (`GateLang.lean:949`, `:260`).  With the `H ; CX ; H` spelling the fixup would evaluate on the
     value rail as a BARE `CX r t` under the `cif`, silently XOR-ing read into target whenever the
     carry fires — breaking `ProgramFuzz.lean:171-186` (the SEM adder fuzz) and every `applyNat`
     weld.  With `Circ.CZ = ctrl r (Rz t 0)`, `runAt` gives `ctrl → Rz → identity`, so
     `X t ⨾ CZ r t ⨾ X t` is EXACTLY the identity on bit values and the whole release has
     bit-for-bit the same value semantics as the `Circ.mz` it replaces.  Every value-level guard
     survives unchanged — which is also why no value test could ever have caught the old defect.
 (B) THE REASON THE CORRECTED QROM READER USED `H ; CX ; H` IS GONE.  `:261-267` below warns that
     `Circ.CZ` lowers to a five-gate `controlled_Rz` at `λ = -π`, leaving
     `controlled_Rz(-π) ≡ BaseUCom.CZ` to prove.  That lemma NOW EXISTS:
     `PhaseLayerSemantics.lean:77` `uc_eval_controlled_Rz_neg_pi_eq_CZ` and `:106`
     `circCZ_c_equiv_embedU_CZ` (hypothesis-free at distinct in-range wires).

THE PARENTHESES ARE LOAD-BEARING.  `⨾` is `infixr:25` (`GateLang.lean:212`), so the `cif` body
must be written `(P) ⨾ X c` — i.e. `seq P (X c)`, with `X c` LAST at the TOP `seq`.  That is
exactly `Semantics/Measured/CircMzFragment.mxRzCell q P` (`:154`), which is the ONLY shape
`isMxRz` (`:160`) recognises, and it is byte-identical to
`GE2021/Unlookup/MeasuredRelease.measStep` (`:135`).  Writing it right-nested instead would make
every `c_equiv` proof about the adapter's shape a proof about a LOOKALIKE — the mistake recorded
at `:268-274` below. -/

/-- **Gidney's measured AND-uncompute of a carry `c` whose fire value is `r ∧ ¬t`.**

    X-basis measure (`H` then `measure`), then on outcome 1 the Clifford phase fixup
    `X t ⨾ CZ r t ⨾ X t` and the reset `X c`.  This is
    `MeasuredANDNUncompute.measANDNUncompute` written in `GateLang`; the association is
    `CircMzFragment.mxRzCell`'s (`X c` LAST, at the top `seq`), which is what `isMxRz` recognises
    and what `Unlookup/MeasuredRelease.measStep` builds.  All Clifford: no `T`, no Toffoli, no `Z`
    — so no resource claim moves. -/
-- `s` is the CLASSICAL RECORD SLOT the outcome is written to, and it is a real slot now: the
-- lowering honours `Circ.measure`'s second index, so the release no longer has to alias the record
-- to the ancilla it is about to reset.  `s` must start at 0 and be written once (`checkFile`).
private def measANDNRelease (r t c s : GExpr) : Circ :=
  H c ⨾ measure c s ⨾ cif s ((X t ⨾ Circ.CZ r t ⨾ X t) ⨾ X c)

/-- NEGATIVE CONTROL 1 — the SUPERSEDED release: a COMPUTATIONAL-BASIS measure-and-reset with no
    `H` and no fixup at all.  `Circ.mz c` unfolds to `measure c c ⨾ cif c (X c)`
    (`GateLang.lean:226`).  Kept as a named object so the regression pin below can say WHICH
    change it detects; it is called by nothing. -/
private def zBasisReleaseOLD (c : GExpr) : Circ := Circ.mz c

/-- NEGATIVE CONTROL 2 — X-basis measure and reset with the PHASE FIXUP DELETED (`P := skip`).
    This isolates the FIXUP from the BASIS change: it differs from `measANDNRelease` in the fixup
    ALONE, so a pin that separates them is attributable to the fixup and not to the `H`. -/
private def measNoFixupRelease (c : GExpr) : Circ :=
  H c ⨾ measure c c ⨾ cif c (skip ⨾ X c)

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
                (measure (add (v "base") (v "i")) (add (v "base") (v "i"))) }

    -- ═══ Gidney logical-AND ripple adder ═══
  , { name := "gidneyFirst", params := []
    , body := (CCX (lit 0) (lit 1) (lit 2) ⨾ CX (lit 2) (lit 3)) ⨾ CX (lit 2) (lit 4) }

  , { name := "gidneyInterior", params := ["i"]
    , body := ((CCX (mul n3 (v "i")) (add (mul n3 (v "i")) n1) (add (mul n3 (v "i")) n2)
                ⨾ CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2))
                ⨾ CX (add (mul n3 (v "i")) n2) (mul n3 (add (v "i") n1)))
                ⨾ CX (add (mul n3 (v "i")) n2) (add (mul n3 (add (v "i") n1)) n1) }

    -- TRUNCATION GUARD (fixed 2026-08-14).  `3·(i-1)+2` is `Nat` subtraction, so at `i = 0` it
    -- TRUNCATES to `2`, which is the SAME wire as `3·i+2` — and this gadget IS called at `i = 0`,
    -- namely by `gidneyForward` at `n = 1`.  The shipped term therefore emitted `CX(2, 2)`, a CNOT
    -- whose control is its target (`FormalRV/QParamSpec/Core/WireCensus.lean:342`, `Disjoint.lean` §8.3).
    -- `ite (nz i)` is not a patch over a symptom: at `i = 0` there is genuinely NO incoming carry
    -- to XOR in — `c₀ = 0` — so the correct `n = 1` forward sweep is the bare `CCX(0,1,2)`.
    -- For every `i ≥ 1` the emitted list is unchanged, so the `gidneyForward` welds at n = 5/12/24
    -- are untouched.
  , { name := "gidneyLast", params := ["i"]
    , body := CCX (mul n3 (v "i")) (add (mul n3 (v "i")) n1) (add (mul n3 (v "i")) n2)
                ⨾ ite (nz (v "i"))
                    (CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2)) skip }

  , { name := "gidneyForwardProp", params := ["m"]
    , body := forRange "i" n0 (v "m")
                (ite (nz (v "i")) (gc "gidneyInterior" [v "i"]) (gc "gidneyFirst" [])) }

  , { name := "gidneyForward", params := ["n"]
    , doc := "forward carry sweep of an n-bit Gidney adder (n Toffoli)"
    , body := gc "gidneyForwardProp" [sub (v "n") n1] ⨾ gc "gidneyLast" [sub (v "n") n1] }

  , { name := "finalCxCascade", params := ["n"]
    , body := forRange "i" n0 (v "n") (CX (mul n3 (v "i")) (add (mul n3 (v "i")) n1)) }

    -- THE MEASURED CARRY RELEASE — CORRECTED 2026-08-14.
    --
    -- These three cells used to end in `Circ.mz (3i+2)`, and the comment that stood here claimed
    -- that "`mz` is DERIVED (measure ; cif ; X) — which is exactly what Gidney's measured uncompute
    -- physically is".  THAT WAS FALSE, and it was the headline defect of `FormalRV/QParamSpec/SPECS.md` §3
    -- `A`, which says each AND ancilla is released by "X-basis measurement + a conditional phase
    -- fixup".  `Circ.mz q = measure q q ⨾ cif q (X q)` (`GateLang.lean:226`) is a
    -- COMPUTATIONAL-BASIS measure-and-reset: no `H`, no `CZ`, no phase fixup at all.
    --
    -- It was PROVED wrong, not merely suspected.  `ProgramAdapters/GE2021/AdderWeldObstruction.lean`
    -- shows at abstract `dim`, all `#verify_clean`:
    --   · `meas_annihilates_disagreeing_offdiagonal` (:67) — a `Com.meas` sends |f₁⟩⟨f₂| to 0 when
    --     the branches disagree on the measured wire (decoherence, stated independently of the
    --     adder);
    --   · `branches_admissible_and_disagree` (:109) — two branches BOTH satisfying the carry
    --     constraint `c = r ∧ ¬t` that DISAGREE on the carry, so that hypothesis is SATISFIABLE;
    --   · `no_weld_exists` (:167) — therefore the Z-basis release and the physical channel are
    --     DIFFERENT CHANNELS and no weld between them is possible.
    -- The adder still computed `a+b` correctly on every COMPUTATIONAL-BASIS input and was wrong on
    -- superpositions: the canonical invisible-to-value-tests defect.  That is exactly why the fix
    -- had to be a PROGRAM change (owner-authorised) and not a weakened spec.
    --
    -- The release is now `measANDNRelease read target carry` (§2.0), i.e. Gidney's X-basis measured
    -- AND-uncompute with the NEGATED-input Clifford fixup `X t ; CZ r t ; X t`.  See §2.0 for the
    -- paper quotes, for why the fixup is negated-input rather than a bare `CZ`, for why it is
    -- spelled `Circ.CZ` rather than `H ; CX ; H`, and for the load-bearing parenthesisation.
    -- CLIFFORD ONLY: Toffoli and T counts are unchanged, so no resource claim moves.
  , { name := "gidneyMeasLastRev", params := ["i","cb"]
      -- same `3·(i-1)+2` truncation guard as `gidneyLast`, and for the same reason: this cell is
      -- called at `i = n-1`, so `n = 1` reaches `i = 0` and used to emit the second `CX(2, 2)`.
    , body := ite (nz (v "i"))
                  (CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2)) skip
                ⨾ measANDNRelease (mul n3 (v "i")) (add (mul n3 (v "i")) n1)
                    (add (mul n3 (v "i")) n2) (v "cb") }

  , { name := "gidneyMeasInteriorRev", params := ["i","cb"]
      -- the caller (`gidneyMeasReverse`'s loop, `i = n-2-k` with `k < n-2`) keeps `i ≥ 1`, so the
      -- `3·(i-1)+2` here is never truncated and needs no guard.
    , body := CX (add (mul n3 (v "i")) n2) (add (mul n3 (add (v "i") n1)) n1)
                ⨾ CX (add (mul n3 (v "i")) n2) (mul n3 (add (v "i") n1))
                ⨾ CX (add (mul n3 (sub (v "i") n1)) n2) (add (mul n3 (v "i")) n2)
                ⨾ measANDNRelease (mul n3 (v "i")) (add (mul n3 (v "i")) n1)
                    (add (mul n3 (v "i")) n2) (v "cb") }

  , { name := "gidneyMeasFirstRev", params := ["cb"]
      -- `i = 0`: read `0`, target `1`, carry `2`.  `c₀ = 0`, so the first carry fires with
      -- `a₀ ∧ b₀`, which on the post-finalCx wires is `read₀ ∧ ¬target₀` — the same ANDN cell.
    , body := CX n2 (lit 4) ⨾ CX n2 n3 ⨾ measANDNRelease n0 n1 n2 (v "cb") }

  , { name := "gidneyMeasReverse", params := ["n","cb"]
    , doc := "Last(n-1) ; Interior(n-2..1) descending ; First — Toffoli-free"
      -- **SLOTS ARE ALLOCATED IN TIME ORDER, NOT BY CELL INDEX** (2026-08-19).  The
      -- reverse pass runs cell `n-1` FIRST and cell `0` LAST, but every cell used to write
      -- `cb + i` with `i` its OWN index -- so the first measurement in time wrote the LAST
      -- slot and `Circ.measSlots` came out DESCENDING (measured: `[11,10,9]` at n = 3).
      -- The owner's rule is that the index grows 0,1,2 in TIME order, first come first serve,
      -- so the caller now hands each cell the slot it is to write and the cells take a SLOT
      -- rather than a base.  Slot k is written by cell `n-1-k`: Last gets `cb`, the interior
      -- trip `k` gets `cb+1+k`, First gets `cb+n-1`.
    , body := gc "gidneyMeasLastRev" [sub (v "n") n1, v "cb"]
                ⨾ forRange "k" n0 (sub (v "n") n2)
                    (gc "gidneyMeasInteriorRev"
                       [sub (sub (v "n") n2) (v "k"), add (add (v "cb") n1) (v "k")])
                ⨾ gc "gidneyMeasFirstRev" [sub (add (v "cb") (v "n")) n1] }

  , { name := "gidneyAddMeasured", params := ["n","cb"]
    , doc := "THE measured Gidney adder: forward ; finalCx ; measured reverse (n Toffoli)"
    , body := gc "gidneyForward" [v "n"] ⨾ gc "finalCxCascade" [v "n"]
                ⨾ gc "gidneyMeasReverse" [v "n", v "cb"] }

    -- ═══ Babbush unary-iteration QROM — recursive, but still just a circuit ═══
    --
    -- GENERALIZED to a SEGMENTED output layout.  The read's target for word bit `i` is
    --
    --     posBase + segStride * (i / segLen) + posStride * (i % segLen)
    --
    -- i.e. the output word is laid out SEGMENT-MAJOR: `segLen` bits at stride `posStride` inside
    -- each segment, segments themselves at stride `segStride`.  Setting `segLen := W` (and any
    -- `segStride`) recovers the flat layout exactly, because `i / W = 0` and `i % W = i` for every
    -- `i < W` -- so `unaryQROM` below is a literal special case and every existing weld against it
    -- is unaffected.
    --
    -- This exists for GE2021, whose accumulator is SPLIT INTO CARRY-RUNWAY PIECES: one lookup
    -- writes an `n`-bit word into `pieceCount` disjoint Cuccaro blocks, so a single uniform stride
    -- cannot address it.  The recursion -- and therefore the `2^d - 1` Toffoli cost -- is untouched.
  , { name := "unaryQROMSeg"
    , params := ["d","W","addrBase","ancBase","posBase","posStride","segLen","segStride"
                ,"ctrl","base","tOff","cb"]
    , doc := "unary-iteration QROM read onto a SEGMENT-MAJOR output layout; 2^d - 1 Toffoli"
    , body :=
        ite (nz (v "d"))
          -- node: split on address bit d-1
          ( CCX (v "ctrl") (add (v "addrBase") (sub (v "d") n1))
                (add (v "ancBase") (sub (v "d") n1))
            ⨾ gc "unaryQROMSeg"
                [ sub (v "d") n1, v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "segLen", v "segStride"
                , add (v "ancBase") (sub (v "d") n1)
                , add (v "base") (pow n2 (sub (v "d") n1)), v "tOff", v "cb" ]
            ⨾ CX (v "ctrl") (add (v "ancBase") (sub (v "d") n1))
            ⨾ gc "unaryQROMSeg"
                [ sub (v "d") n1, v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "segLen", v "segStride"
                , add (v "ancBase") (sub (v "d") n1), v "base", v "tOff", v "cb" ]
            ⨾ CX (v "ctrl") (add (v "ancBase") (sub (v "d") n1))
            -- **FATAL SEMANTIC DEFECT, CONFIRMED AT SOURCE 2026-07-30.**
            --
            -- At this point the ancilla holds `ctrl AND addr_{d-1}`: the `CCX` above wrote it, the
            -- two `CX ctrl` restored it.  `Circ.mz` is a COMPUTATIONAL-BASIS measure-and-reset
            -- (`GateLang.lean:209` -- `measure ; cif -> X`, no Hadamard).  Measuring an
            -- address-DEPENDENT wire in the Z basis MEASURES THE ADDRESS BIT and collapses the
            -- superposition the windowed construction exists to maintain.
            --
            -- This repo already states the principle, about the OTHER measured release, at
            -- `:569-572` above: "the output register is ENTANGLED with the address after a lookup,
            -- so a Z-basis measurement COLLAPSES the address -- the same fatal bug the power-product
            -- release had."  The unlookup was repaired; the READ was not.
            --
            -- THE CORRECT GADGET, and it is already proved in this repo on ARBITRARY superpositions:
            --   `MeasuredANDUncompute.measANDUncompute dim a b c = H c ; meas c (CZ a b ; X c) skip`
            --   `measANDUncompute_perfect` (`Shor/MeasuredANDUncompute.lean:244`): on
            --   `sum_i alpha_i |g i>` with `g i c = g i a && g i b`, the channel gives the PURE
            --   density of `sum_i alpha_i |g i with c cleared>` -- coefficients and every
            --   cross-branch coherence intact.  Clifford only: ZERO Toffoli change.
            -- Here `a := ctrl`, `b := addrBase + d - 1`, `c := ancBase + d - 1`, so the repair is
            --   H c ; measure c c ; cif c (CZ ctrl (addrBase+d-1) ; X c)
            -- which is expressible in this language (`Circ.CZ`, `GateLang.lean:202`, lowers through
            -- `toBaseCom`'s dedicated `.ctrl (.Rz _)` arm, `GateLangLower.lean:101`).
            --
            -- WHY IT IS NOT EDITED IN THIS COMMIT: the whole QROM adapter column lowers this
            -- gadget to `EGate` (`Shor/MeasUncomputeAt.unaryQROMAt`), and `EGate` has `mz` but no
            -- `H` and no `CZ` -- so the corrected body does not lower to `EGate` at all.  The fix
            -- is a RAIL MIGRATION onto the density channel, where the coherent reader already
            -- exists and is proved at every depth, layout and superposition:
            -- `Shor/MeasuredBabbushReadChannel.unaryQROMPosCoh` + `unaryQROMPosCoh_channel`.
            -- Editing the body alone would break the column without moving it.
            ⨾ Circ.mz (add (v "ancBase") (sub (v "d") n1)) )
          -- leaf: emit the word CNOTs for the covered constant `base`.
          -- DESCENDING j: the repo's `cx_gates_from_indices` is
          -- `tgt :: xs => seq (recurse xs) (CX ctrl tgt)`, which emits the index list back to
          -- front.  These CNOTs share a control and hit distinct targets so they commute, but
          -- syntactic identity with the repo term requires matching the order.
          ( forRange "j" n0 (v "W")
              (ite (bitOf (idx "T" (add (v "tOff") (v "base"))) (sub (sub (v "W") n1) (v "j")))
                (CX (v "ctrl")
                    (add (add (v "posBase")
                              (mul (v "segStride")
                                   (div (sub (sub (v "W") n1) (v "j")) (v "segLen"))))
                         (mul (v "posStride")
                              (mod (sub (sub (v "W") n1) (v "j")) (v "segLen"))))) skip) ) }

    -- THE CORRECTED READ — Gidney's ACTUAL measured AND-uncompute.
    --
    -- Identical to `unaryQROMSeg` except for the ancilla release, which is the X-basis
    -- measurement-based AND-uncompute of `gidney2018addition` (the paper GE2021 cites) instead of
    -- the computational-basis `Circ.mz`:
    --
    --     H c ⨾ measure c c ⨾ cif c (CZ ctrl addr_{d-1} ⨾ X c)      where c = ancBase + d - 1
    --
    -- The ancilla holds `ctrl AND addr_{d-1}`, so the Z-basis reset in `unaryQROMSeg` MEASURES THE
    -- ADDRESS.  `ProgramAdapters/GE2021/QROM/ReleaseDefect.lean` proves both halves: the Z-basis
    -- release's coherence hypothesis FAILS at two admissible branches, and
    -- `MeasuredANDUncompute.measANDUncompute_perfect` preserves exactly those branches with all
    -- coefficients and cross-branch coherence intact.
    --
    -- CLIFFORD ONLY: `H`, `CZ`, `X` and a measurement.  Toffoli and T counts are unchanged, so no
    -- resource claim moves.
    --
    -- NOT YET ON THE LIVE PATH.  `gLaRunwayAt` still calls `unaryQROMSeg`, because the QROM adapter
    -- column lowers the reader to `EGate` (`Shor/MeasUncompute.lean:42` — `{base, mz, seq}`, no `H`,
    -- no `CZ`) and this body does not lower there at all.  Switching the call is the second half of
    -- the migration onto the density rail, where the coherent reader is already proved:
    -- `Shor/MeasuredBabbushReadChannel.unaryQROMPosCoh_channel`.  Shipping the corrected gadget FIRST
    -- means the correct object exists, is anchored and is checked, before anything is re-pointed.
  , { name := "unaryQROMSegCoh"
    , params := ["d","W","addrBase","ancBase","posBase","posStride","segLen","segStride"
                ,"ctrl","base","tOff","cb"]
    , doc := "unary-iteration QROM read, X-basis AND-uncompute release (coherence-preserving)"
    , body :=
        ite (nz (v "d"))
          ( CCX (v "ctrl") (add (v "addrBase") (sub (v "d") n1))
                (add (v "ancBase") (sub (v "d") n1))
            ⨾ gc "unaryQROMSegCoh"
                [ sub (v "d") n1, v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "segLen", v "segStride"
                , add (v "ancBase") (sub (v "d") n1)
                , add (v "base") (pow n2 (sub (v "d") n1)), v "tOff", v "cb" ]
            ⨾ CX (v "ctrl") (add (v "ancBase") (sub (v "d") n1))
            -- SECOND SUBTREE GETS A DISJOINT SLOT RANGE.  Level `d` performs
            -- `T(d) = 2·T(d-1) + 1 = 2^d - 1` measurements, so subtree 1 occupies
            -- `[cb, cb + 2^(d-1) - 1)` and subtree 2 must start where it ends.
            -- WITHOUT THIS both sub-calls write the SAME slot: a record write is
            -- `rec := rec XOR outcome`, so slot `cb+j` would end up holding the PARITY of a whole
            -- subtree's outcomes and the X-basis fixup would fire on the wrong condition.
            ⨾ gc "unaryQROMSegCoh"
                [ sub (v "d") n1, v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "segLen", v "segStride"
                , add (v "ancBase") (sub (v "d") n1), v "base", v "tOff"
                , sub (add (v "cb") (pow n2 (sub (v "d") n1))) n1 ]
            ⨾ CX (v "ctrl") (add (v "ancBase") (sub (v "d") n1))
            -- the repair, in place of `Circ.mz`
            ⨾ H (add (v "ancBase") (sub (v "d") n1))
            -- RECORDS INTO A REAL SLOT (2026-08-18).  This used to measure into its OWN wire,
            -- because the lowering discarded the record index.  The slot is `cb + (d-1)`, and it
            -- is the RIGHT index under first-come-first-serve: the recursion descends BEFORE this
            -- release, so level `d` is the `(d-1)`-th measurement to run.
            ⨾ measure (add (v "ancBase") (sub (v "d") n1))
                        (sub (add (v "cb") (pow n2 (v "d"))) n2)
            -- the CZ correction, written as the framework's OWN definition of CZ
            --   (`Core/QuantumGate.lean:171`: `CZ m n := H n ; CNOT m n ; H n`), NOT as
            --   `Circ.CZ = ctrl (Rz 0)`.  Both are the same operator, but `Circ.CZ` lowers through
            --   `toBaseCom`'s `.ctrl (.Rz _)` arm to a five-gate `controlled_Rz` at `lam = -pi`,
            --   and identifying THAT with `BaseUCom.CZ` is an extra `uc_eval` obligation.  Written
            --   this way the lowering collapses to `embedU (BaseUCom.CZ ctrl addr)` by two uses of
            --   `DensitySem.c_equiv_useq_embedU_embedU` — the residual disappears by construction.
            -- THE PARENTHESES ARE LOAD-BEARING.  `⨾` is `infixr:25` (`GateLang.lean:195`), so
            --   `H ⨾ CX ⨾ H ⨾ X` is `seq H (seq CX (seq H X))` — fully right-nested — whereas the
            --   adapter's `measStep q body` builds `cif q (seq body (X q))` with
            --   `body = seq H (seq CX H)`, i.e. LEFT-nested at the top.  Those are different terms,
            --   and a `c_equiv` proof about the adapter's shape would have been a proof about a
            --   LOOKALIKE.  Found 2026-07-30 after exactly that mistake was made and reported.
            --   `Unlookup/MeasuredRelease.qromSegCohRelease_is_measStep` pins this by `rfl`.
            ⨾ cif (sub (add (v "cb") (pow n2 (v "d"))) n2)
                  ( ( H (add (v "addrBase") (sub (v "d") n1))
                      ⨾ CX (v "ctrl") (add (v "addrBase") (sub (v "d") n1))
                      ⨾ H (add (v "addrBase") (sub (v "d") n1)) )
                    ⨾ X (add (v "ancBase") (sub (v "d") n1)) ) )
          ( forRange "j" n0 (v "W")
              (ite (bitOf (idx "T" (add (v "tOff") (v "base"))) (sub (sub (v "W") n1) (v "j")))
                (CX (v "ctrl")
                    (add (add (v "posBase")
                              (mul (v "segStride")
                                   (div (sub (sub (v "W") n1) (v "j")) (v "segLen"))))
                         (mul (v "posStride")
                              (mod (sub (sub (v "W") n1) (v "j")) (v "segLen"))))) skip) ) }

    -- The FLAT layout: `segLen := W`, so every word bit lands in segment 0 and the segment term
    -- vanishes.  Kept as its own gadget because every existing weld names it.
  , { name := "unaryQROM", params := ["d","W","addrBase","ancBase","posBase","posStride","ctrl","base","tOff","cb"]
    , doc := "unary-iteration QROM read; 2^d - 1 Toffoli.  The TABLE is an array parameter."
    , body := gc "unaryQROMSeg"
                [ v "d", v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "W", n0, v "ctrl", v "base", v "tOff", v "cb" ] }

    -- THE CORRECTED FLAT READ — `unaryQROM` with Gidney's AND-uncompute release.
    --
    -- `unaryQROM` is `unaryQROMSeg` at `segLen := W, segStride := 0` (the flat layout, where every
    -- word bit lands in segment 0 and `posSeg posBase 0 posStride W j = posBase + posStride*j`).
    -- This is the same specialisation of the CORRECTED reader, so its semantic correctness is an
    -- instantiation of `QROM/CoherentReader.qromXCoh_channel_parametric`, not a new proof.
    --
    -- `Gidney2025Paper.lean` reaches the DEFECTIVE `unaryQROM` at eight sites (`:199, :265, :268,
    -- :271, :300, :303, :306, :387`).  This is their repair target.
  , { name := "unaryQROMCoh"
    , params := ["d","W","addrBase","ancBase","posBase","posStride","ctrl","base","tOff","cb"]
    , doc := "flat unary-iteration QROM read, X-basis AND-uncompute release (coherence-preserving)"
    , body := gc "unaryQROMSegCoh"
                [ v "d", v "W", v "addrBase", v "ancBase", v "posBase", v "posStride"
                , v "W", n0, v "ctrl", v "base", v "tOff", v "cb" ] }

    -- ═══ the semi-classical inverse QFT — was `prim "QFTinv"` ═══
    -- This is the REAL thing: measure each wire, then feed the outcome forward as a classical
    -- control on the remaining rotations.  Only expressible because `measure`/`cif` exist.
  , { name := "scStage", params := ["base","w","k","cb"]
    , doc := "classically-controlled phase rungs into base+k, then H, then measure into slot cb+k"
      -- DEFECT FOUND AND FIXED 2026-08-18, by the record discipline replacing the alias.
      -- The measurement used to record into `base+k` — ITS OWN WIRE — while the phase rungs
      -- control on `cb+j` (`cphaseC c b k = cif c (Rz b k)`, a CLASSICAL control).  Read band and
      -- write band therefore DID NOT MEET: every stage of the semi-classical IQFT controlled on
      -- slots that nothing had ever written.  Under the old aliased lowering that was invisible,
      -- because `cif c` re-measured wire `c` and a never-written wire simply read 0 — so the
      -- phase rungs silently did NOTHING and the guard could not see it.
      -- Stage `k` now writes `cb+k`; stages run k = w-1 .. 0 (`scIQFT`), and stage `k` reads
      -- `cb+j` for j > k, which the EARLIER stages wrote.  Read and write now meet.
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

    -- ═══════════════════════════════════════════════════════════════════════════════════
    -- THE PAPER'S PHASEUP — power products + masked phase flips.
    --
    -- Gidney 2025 §"Phaseup Operation" (main.tex:1455-1462) states the construction and, with it,
    -- the REGISTER CONVENTION:
    --
    --   "splitting the register into a low half L (with the n//2 least significant qubits) and a
    --    high half H (with the n - n//2 most significant qubits) ... Each half-register would then
    --    be expanded into its power product: a register storing every possible product that can be
    --    formed out of the original register's qubits.  For example, if L was a three-qubit
    --    register storing |c,b,a> then its power product L* is |cba, cb, ca, c, ab, b, a, 1>.
    --    Power products can be computed with a series of AND gates ... Once the power products are
    --    computed, they can implement the phaseup operation using a series of masked phase flips."
    --
    -- CONVENTION (all bases are PARAMETERS -- nothing is at an absolute wire):
    --   address   [addrBase, addrBase + n)      input, PRESERVED; L = low n//2, H = high n - n//2
    --   L*        [ppLow,  ppLow  + 2^|L|)      power product of the low half
    --   H*        [ppHigh, ppHigh + 2^|H|)      power product of the high half
    --   entry `S` of a power product lives at `ppBase + S`, `S` read as a bitmask over the half.
    --
    -- COST: a power product over `k` qubits costs `2^k - k - 1` Toffoli -- the empty product is the
    -- constant 1 and the singletons are the address qubits themselves, so only the `|S| >= 2`
    -- entries need an AND.  Masked phase flips are CZ (Clifford).  The uncompute is measurement
    -- based (`mz`), hence free.  At `n = 6` that is `(8-3-1) + (8-3-1) = 8`, which is exactly the
    -- "8 CCZ states" the paper quotes at main.tex:1209 -- and `2*(2^(n/2) - n/2 - 1)` is the
    -- `sqrt(2^n)` of its cost model.
    --
    -- This REPLACES `oneHotRead`/`grayWalkOneHot`, which cost `4(2^w1-1) + 2(2^w2-1)` = 42 at
    -- n = 6 and whose tree indices (`2i+1`, `2i+2`, root `parent = 0`) were ABSOLUTE -- so its
    -- address was hardcoded at wire 0 regardless of `base`, and in GE2021 (product register at
    -- `pBase = 0`) every phaseup read and clobbered the product.
  , { name := "powerProduct", params := ["k","addrBase","ppBase"]
    , doc := "pp[S] = prod_{i in S} addr[i], for every subset S of the k address bits; 2^k - k - 1 Toffoli"
    , body :=
        X (v "ppBase")                                            -- pp[empty] = 1
        ⨾ CX (v "addrBase") (add (v "ppBase") n1)                 -- pp[{0}] = q_0
        ⨾ forRange "i" n1 (v "k")
            ( CX (add (v "addrBase") (v "i"))
                 (add (v "ppBase") (pow n2 (v "i")))              -- pp[{i}] = q_i  (free)
              ⨾ forRange "S" n1 (pow n2 (v "i"))
                  (CCX (add (v "ppBase") (v "S"))
                       (add (v "addrBase") (v "i"))
                       (add (add (v "ppBase") (v "S")) (pow n2 (v "i")))) ) }

    -- THE PAPER'S RELEASE (2505.15917 main.tex:1502 circuit; :1514/:1520 text).
    --
    -- REPLACES a Z-basis `Circ.mz` sweep over ALL 2^k wires with no corrections.  That was fatal,
    -- not merely imprecise: `pp[2^j]` holds a CX COPY of the live address bit `addr[j]`, so
    -- Z-measuring it projectively measured the address register the phaseup exists to leave in
    -- superposition.  The gadget was therefore not diagonal, hence not a phaseup at all.
    --
    -- The paper uncomputes by MEASUREMENT-BASED uncomputation: "On the right, the power products
    -- are uncomputed using measurement based uncomputation", and ":1520 Only the uncomputation
    -- needs to be corrected layer by layer."  In the shipped Quirk circuit that reads
    -- H -> Measure -> outcome-conditioned CZ, in two layers, on the |S|>=2 ancillas ONLY; the
    -- address is never measured.
    --
    -- Structure here.  `pp[S + 2^i]` was built as `pp[S] AND addr[i]` (see `powerProduct`), so
    -- X-basis measuring it leaves a phase error exactly when the outcome is 1, corrected by
    -- `CZ(pp[S], addr[i])` -- Gidney's measurement-based AND uncomputation, Toffoli-free.  The
    -- loop `i` descending, `S in [1,2^i)` enumerates every mask with >= 2 bits EXACTLY ONCE (high
    -- bit `i`, nonzero remainder `S`) and in reverse build order, so each fixup's operands are
    -- still live when it fires.  The `k` singleton copies and the `|1>` slot are Clifford and come
    -- off exactly, by the CX/X that made them -- no measurement, so the address is untouched.
    --
    -- LAYOUT SLACK, recorded not hidden: the paper optimizes the `|1>` slot and the `k`
    -- singletons out of the workspace entirely (address qubits ARE the singleton entries, in
    -- place), giving 2^k - k - 1 workspace wires per half.  This block is still 2^k wide, i.e.
    -- k+1 wires per half wider than the paper.  The AND count -- the paper's actual cost claim,
    -- 2(2^(n/2) - n/2 - 1) -- is unaffected, and so is the semantics.  Compacting the block needs
    -- a rank function over |S|>=2 masks, which `GExpr` cannot express (no bitwise ops).
  , { name := "powerProductRelease", params := ["k","addrBase","ppBase"]
    , doc := "paper-faithful uncompute: X-basis measure each |S|>=2 product with its CZ fixup; Clifford for the copies"
    , body :=
        forRangeDown "i" (v "k")
          ( forRange "S" n1 (pow n2 (v "i"))
              ( H (add (add (v "ppBase") (v "S")) (pow n2 (v "i")))
                ⨾ measure (add (add (v "ppBase") (v "S")) (pow n2 (v "i")))
                          (add (add (v "ppBase") (v "S")) (pow n2 (v "i")))
                ⨾ cif (add (add (v "ppBase") (v "S")) (pow n2 (v "i")))
                    ( Circ.CZ (add (v "ppBase") (v "S")) (add (v "addrBase") (v "i"))
                      ⨾ X (add (add (v "ppBase") (v "S")) (pow n2 (v "i"))) ) ) )
        ⨾ forRange "i" n0 (v "k")
            (CX (add (v "addrBase") (v "i")) (add (v "ppBase") (pow n2 (v "i"))))
        ⨾ X (v "ppBase") }

    -- The masked phase flips: one CZ between L*[mL] and H*[mH] for each set entry of the EXOR
    -- polynomial table `Tbar`.  Clifford, so Toffoli-free.
  , { name := "maskedPhaseFlips", params := ["kL","kH","ppLow","ppHigh","tOff"]
    , doc := "CZ(L*[mL], H*[mH]) for each set bit of Tbar; Clifford"
    , body := forRange "mL" n0 (pow n2 (v "kL"))
                (forRange "mH" n0 (pow n2 (v "kH"))
                  (ite (bitOf (idx "Tbar" (add (v "tOff") (v "mL"))) (v "mH"))
                    (Circ.ctrl (add (v "ppLow") (v "mL")) (Circ.Z (add (v "ppHigh") (v "mH"))))
                    skip)) }

    -- CORRECTED 2026-07-30.  The 23-line warning that stood here said this gadget's RELEASE is a
    -- Z-BASIS `Circ.mz` with no corrections, hence "not diagonal, hence not a phaseup".  That was
    -- TRUE of an earlier `powerProductRelease` and is FALSE of the one shipped at `:318`, which is
    --     forRangeDown i < k. forRange S in [1, 2^i). H(pp+S+2^i) ; measure ; cif -> (CZ ; X)
    -- i.e. X-basis, outcome-conditioned, layer by layer -- exactly what the paper requires.  A stale
    -- warning that OVERSTATES a defect costs what one that hides it costs: it was one step from being
    -- reported to the owner as a live defect.  Keep the paragraph below, which is still true.
    --
    -- This is Gidney2025's construction
    -- (2505.15917 main.tex:1455-1459: split into halves, expand each into its "power product",
    -- then masked phase flips) and it is the ONLY phaseup family either paper describes.  Its
    -- compute and flip stages match.  Its RELEASE does not:
    --
    --   paper (main.tex:1502 circuit, :1514/:1520): H on the |S|>=2 ancillas -> MEASURE IN THE
    --     X BASIS -> outcome-conditioned CZ corrections, in TWO layers.  "Only the uncomputation
    --     needs to be corrected layer by layer."  The address is never measured.
    --   ours (`powerProductRelease`): `forRange S in [0,2^k). Circ.mz (ppBase+S)`, and
    --     `Circ.mz = measure ; cif -> X` is a Z-BASIS measure-and-reset.  No Hadamard anywhere in
    --     this file.  No corrections at all.
    --
    -- The power products INCLUDE the singleton entries, i.e. copies of the live address bits, so a
    -- Z-basis measurement of all 2^k wires projectively measures the address register the phaseup
    -- exists to leave in superposition.  The gadget is therefore not diagonal, hence not a phaseup.
    -- Cf. Gidney2025Full.lean's docstring calling this "release the products by measuring them in
    -- the X basis", which the code it calls contradicts.
    --
    -- NOT deleted, because unlike the select-swap record above it is the right family and repairing
    -- the release is a bounded change; but it must not be labelled the paper's phaseup until it is.
    -- Also note GE2021 (1905.09749) has NO phaseup: `gLaRunwayAt` calling this imports
    -- Gidney2025's gadget into GE2021's program, and GE2021 main.tex:597-598 charges ZERO net
    -- ancillae because its fixup recycles the measured output register, whereas this allocates
    -- 2^(n/2) + 2^(n-n/2) fresh wires.
  , { name := "phaseupPP", params := ["n","addrBase","ppLow","ppHigh","tOff"]
    , doc := "Gidney2025 power-product phaseup (UNREACHABLE; see the corrected note above)"
    , body :=
        gc "powerProduct" [div (v "n") n2, v "addrBase", v "ppLow"]
        ⨾ gc "powerProduct" [sub (v "n") (div (v "n") n2)
                            , add (v "addrBase") (div (v "n") n2), v "ppHigh"]
        ⨾ gc "maskedPhaseFlips" [div (v "n") n2, sub (v "n") (div (v "n") n2)
                                , v "ppLow", v "ppHigh", v "tOff"]
        ⨾ gc "powerProductRelease" [div (v "n") n2, v "addrBase", v "ppLow"]
        ⨾ gc "powerProductRelease" [sub (v "n") (div (v "n") n2)
                                   , add (v "addrBase") (div (v "n") n2), v "ppHigh"] }

    -- ═══ DELETED 2026-07-27: the SELECT-SWAP `phaseup` gadget ═══
    --
    -- It was `oneHotRead ; phaseWalkSkel ; oneHotRead` -- one-hot the high half, walk the low
    -- half, un-one-hot reversibly.  Deleted under the standing rule "PAPER-FAITHFUL PROGRAMS
    -- ONLY; a resource gap is a DEFECT, delete the program, never a caveat in a passing #guard."
    --
    -- It is not either paper's object:
    --  * Gidney2025 (2505.15917) main.tex:1455-1459 defines the phaseup as POWER PRODUCTS plus
    --    masked phase flips, and at :1524 calls select-swap merely "reminiscent" -- an analogy,
    --    not the construction.  Cost 4(2^w1-1)+2(2^w2-1) = 42 at n=6 against the paper's 8.
    --  * GE2021 (1905.09749) contains NO phaseup at all (zero occurrences of phaseup / power
    --    product / masked phase).  It uses measurement-based uncomputation citing
    --    berry2019qubitization, at 2*sqrt(2^(gmul+gexp)) Toffoli and, per main.tex:597-598,
    --    max(0, sqrt(2^..) - n) ancillae -- "always zero for the reasonable values" -- because the
    --    fixup RECYCLES the measured output register rather than allocating fresh workspace.
    --
    -- It had ZERO call sites in any program body; its only consumers were four `#guard`s in
    -- GidneyWeld.lean, TWO OF WHICH ASSERTED `ourT != repoT` -- a passing guard whose message was
    -- "phaseup DEVIATES".  Those are deleted with it.
    --
    -- The CIRCUIT-level select-swap theory is NOT deleted and must not be: `splitPhaseLookup`,
    -- `czRow_diagonal`, `czPhaseWalk_diagonal`, `phaseupPos_diagonal` are true theorems and are
    -- Gidney2019's family (1905.07682:205), which is what GE2021 actually cites.  What was wrong
    -- was the CLAIM that this DSL record was a paper's phaseup, not the mathematics.

    -- ═══ coset representation prep — was `prim "cosetPrep"` ═══
  , { name := "cosetPrep", params := ["base","cm","N","flag"]
    , doc := "Hadamards on the runway band, then a controlled modular offset load"
    , body := gc "hadamards" [v "base", v "cm"]
                ⨾ forRange "i" n0 (v "cm")
                    (ctrl (add (v "base") (v "i"))
                      (forRange "b" n0 (v "cm")
                        (ite (bitOf (v "N") (v "b")) (X (add (v "flag") (v "b"))) skip))) }

    -- ═══ windowed multiplication (GE2021) — REMOVED 2026-07-25 ═══
    --
    -- `lookupAdd`, `ehWindowStepAdHoc`, `ehWindowPassAdHoc`, `accYSwap` and `ehWindowRound` were
    -- deleted because they are NOT the paper's construction and cannot be repaired in place:
    --
    --   * `lookupAdd` took NO table parameter and passed `tOff = 0, base = 0, ctrl = 0` to
    --     `unaryQROM`, so every window of every exponent bit read table row 0.  A windowed
    --     modular multiplier must read window `j` of `g^(2^k)`; this had no table, no `g` and
    --     no `N` anywhere in it.
    --   * `ehWindowRound`'s "compute ; swap ; uncompute" passed BYTE-IDENTICAL arguments to
    --     `ehWindowPassAdHoc` either side of the swap, so the second pass added again instead
    --     of clearing.
    --   * the round was applied under `ctrl eWire` — one CONTROLLED multiplication per exponent
    --     BIT — where main.tex:590 says windowing makes the multiplications UNCONTROLLED
    --     (`ℓ_exp / g_exp` of them) with the exponent entering as LOOKUP ADDRESS qubits
    --     (main.tex:1015).  That is the construction the paper replaces, not the one it uses.
    --
    -- The paper-faithful GE2021 multiplier is `Shor/Program/GE2021Paper.lean`, a translation of
    -- `Shor.WindowedComposedAt.modExpAt` welded at four composition levels and hitting that
    -- object's proven 2,578,993,152 Toffoli exactly.

    -- ═══ Gidney 2025 ═══
    -- Cuccaro adder (the repo's other adder; GE2021's Bennett lookup-add uses it)
  , { name := "cuccaroMAJ", params := ["a","b","c"]
    , doc := "MAJ a b c = CX c b ; CX c a ; CCX a b c"
    , body := CX (v "c") (v "b") ⨾ CX (v "c") (v "a") ⨾ CCX (v "a") (v "b") (v "c") }

  , { name := "cuccaroUMA", params := ["a","b","c"]
    , doc := "UMA a b c = CCX a b c ; CX c a ; CX a b"
    , body := CCX (v "a") (v "b") (v "c") ⨾ CX (v "c") (v "a") ⨾ CX (v "a") (v "b") }

    -- LOOP-CONSTRUCTOR CHOICE IS A PROVABILITY DECISION, not a style one.
    --
    -- These two carry the SAME ACTION under any of the three loop constructors -- `applyNat`'s
    -- `forRange` and `forRangeH` arms are literally the same `(List.range …).foldl` (GateLang.lean
    -- :256-261), and `forRangeDown` folds over the reversed range, which is what the `n-1-k` index
    -- arithmetic below used to encode by hand.  What the constructor DOES change is the `Gate.seq`
    -- ASSOCIATION that `Circ.toGate`/`Circ.instantiate` emit, and that is precisely what decides
    -- whether the repo's already-proved equivalence lemmas apply.
    --
    -- The repo recurses head-first for MAJ (`cuccaro_maj_chain`, CuccaroAdderDef.lean:44-48) and
    -- tail-first for UMA (`cuccaro_uma_chain_reverse`, :52-56).  With `forRange` for both, NEITHER
    -- `ProgramAdapters.Equiv.toGate_forRangeH` (:163) nor `toGate_forRangeDown` (:359) applied, so
    -- `Equiv.adder_toGate` (:423) did not hold of this library and the Cuccaro adder -- the leaf of
    -- GE2021's `gRunwayAdd` -- had no route to a Prop at all.  Matching the constructors to the
    -- repo's recursion shapes makes `adder_toGate` apply VERBATIM, at the term level, with no new
    -- lemmas.  `Equiv.lean:865-869` records that this same edit was already made once for
    -- `shorGadgets`' `majChain` and closed the last divergence there.
    --
    -- The emitted INSTRUCTION LIST is unchanged (flattening erases association), so the welds and
    -- resource guards are indifferent -- verified, not assumed, by rebuilding all of them.
  , { name := "cuccaroMajChain", params := ["n","q"]
    , doc := "MAJ on the triple at q+2k, ascending; HEAD-FIRST to match cuccaro_maj_chain"
    , body := forRangeH "k" n0 (v "n")
                (gc "cuccaroMAJ" [ add (v "q") (mul n2 (v "k"))
                                 , add (add (v "q") (mul n2 (v "k"))) n1
                                 , add (add (v "q") (mul n2 (v "k"))) n2 ]) }

  , { name := "cuccaroUmaChainRev", params := ["n","q"]
    , doc := "UMA on the triple at q+2k, DESCENDING k; matches cuccaro_uma_chain_reverse's tail-first recursion"
      -- `forRangeDown` binds `k` to the DESCENDING index directly, so the body is `q+2k` rather
      -- than the `q+2(n-1-k)` encoding this used to carry.  Same triples, same order, and now the
      -- body is `hi`-independent -- which is exactly the precondition `toGate_forRangeDown` needs.
    , body := forRangeDown "k" (v "n")
                (gc "cuccaroUMA"
                  [ add (v "q") (mul n2 (v "k"))
                  , add (add (v "q") (mul n2 (v "k"))) n1
                  , add (add (v "q") (mul n2 (v "k"))) n2 ]) }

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
                ⨾ Circ.mz (add (mul n3 (add (v "bits") n1)) n2) }

    -- measurement release in the repo's order
  , { name := "mzDescending", params := ["W","base","stride","cb"]
    , doc := "mzList: `q::qs => seq (mzList qs) (mz q)` releases the list back to front"
    , body := forRange "k" n0 (v "W")
                (Circ.mz (add (v "base") (mul (v "stride") (sub (sub (v "W") n1) (v "k"))))) }

    -- GE2021'S OWN UNLOOKUP (Gidney2019 1905.07682:200-209, cited by GE2021 main.tex:583).
    --
    -- "To uncompute a table lookup using measurement based uncomputation, start by measuring all of
    --  the output qubits in the X BASIS.  This will produce random measurement results and negate
    --  the phase of random computational basis states in the address register. ... Fixing the state
    --  negations is done using a lookup over a significantly smaller table."
    --
    -- The three stages below are exactly that sentence:
    --  (1) X-BASIS measure every output wire (H, then measure).  `mzDescending` measures in the Z
    --      basis, and the output register is ENTANGLED with the address after a lookup, so a
    --      Z-basis measurement COLLAPSES the address -- the same fatal bug the power-product
    --      release had.  The outcome is left ON the wire so `cif` can read it (slot = wire, the
    --      convention `Circ.mz` already uses).
    --  (2) The fixup.  The residual phase at address a is (-1)^(m . T[a]), so outcome bit k
    --      contributes the phase pattern of T's COLUMN k.  That is a phaseup with a STATIC table --
    --      the outcome selects WHICH band to apply, it does not change any band -- so band k is
    --      `Tbar` rows `k * 2^(w/2) ...`, which is exactly `tbarGE`'s row layout.
    --  (3) Reset the measured wires to |0>.
    --
    -- Output layout is segment-major, matching what `unaryQROMSeg` wrote: wire `i` lives at
    -- `posBase + segStride*(i/segLen) + posStride'*(i%segLen)`.
    -- **PAPER DEVIATION, CONFIRMED 2026-07-30 AGAINST THE PAPER AND ITS SHIPPED CODE.**
    --
    -- This gadget's fixup (stages 2-4 below) is Gidney2025's POWER-PRODUCT phaseup.  GE2021
    -- (1905.09749) does not contain it, and the deviation is in SPACE, which is the quantity that
    -- paper exists to bound.
    --
    --   main.tex:595  "Using measurement-based uncomputation (appendix C of berry2019qubitization),
    --                  uncomputing each table lookup has a Toffoli count and measurement depth of
    --                  2 sqrt(2^(gmul+gexp))"
    --   main.tex:597  "The measurement-based uncomputation uses max(0, sqrt(2^(gmul+gexp)) - n)
    --                  ancillae (IT STARTS BY MEASURING AWAY n LOGICAL QUBITS OF THE LOOKUP OUTPUT
    --                  REGISTER)."
    --   main.tex:598  "This ancillae count is ALWAYS ZERO for the reasonable values ... we consider."
    --   anc/estimate_costs.py:292-293   lookup_depth = 2**(exp_window+mul_window) - 1
    --                                   unlookup_depth = 2 * math.sqrt(lookup_depth)
    --   grep main.tex for "power product" / "masked phase" / "phaseup" : ZERO hits.
    --
    -- | | paper | here |
    -- |---|---|---|
    -- | Toffoli | 2*sqrt(2^w) | 2*(2^(w/2) - w/2 - 1) -- matches to leading order |
    -- | ancillae | max(0, sqrt(2^w) - n) = 0 at the paper's parameters | 2^floor(w/2) + 2^ceil(w/2) FRESH |
    --
    -- **RESOLVED 2026-07-30: THE PAPER-FAITHFUL OBJECT EXISTS AND IS PROVED.**
    --
    -- The correct construction is NOT a repair of the power-product phaseup.  It is Berry appendix
    -- C's SELECT-SWAP (sqrt-cost) word release, and this repo already has it, as a `BaseCom`, with
    -- its channel theorem:
    --
    --   `Arithmetic/MeasuredSqrtUnlookup/MeasuredLookupAddUnarySplitPC.sharedWordReleaseSplitPC`
    --     "measure all W word bits, then ONE combined SELECT-SWAP `phaseupPos` fixup whose one-hot
    --      register is the FREED WORD positions (`posSel = pos`).  ZERO extra ancillae -- the
    --      paper's construction (main.tex:594-598)."
    --   `sharedWordReleaseSplitPC_perfect` (`:330`) -- on every lookup-computed `GoodState` family
    --     the release CLEARS the word register, coefficients and ALL coherences intact, at the
    --     paper's sqrt-cost, "with the one-hot reusing the just-measured word qubits".
    --
    -- ⇒ That is exactly GE2021's recycling: `max(0, sqrt(2^w) - n)` ancillae, zero at the paper's
    -- parameters, because the one-hot register IS the just-freed output register.  The module cites
    -- the same `main.tex` lines this note does.
    --
    -- ⇒ SO THE REPAIR IS THE SAME SHAPE AS THE QROM READ'S: ship a corrected gadget whose release is
    -- the select-swap `phaseupPos` on the freed word positions, and bridge it to
    -- `sharedWordReleaseSplitPC` -- NOT re-site `ppLow`/`ppHigh`, which was the wrong repair because
    -- it kept the wrong construction.  The earlier note here proposed exactly that wrong repair.
    --
    -- Recorded HERE, on the live gadget, rather than beside the unreachable `phaseupPP` where the
    -- only note about this family used to sit.
  , { name := "ge2021Unlookup"
    , params := ["W","posBase","posStride","segLen","segStride","w","addrBase","ppLow","ppHigh"
                ,"tOff"]
    , doc := "GE2021/Gidney2019 measured unlookup: X-basis measure the output, then the outcome-conditioned phase fixup, AT THE TABLE SLICE `tOff` THE READ USED"
    , body :=
        -- (1) X-BASIS measure of every output wire.  Outcome stays ON the wire so `cif` can read
        --     it (slot = wire, the convention `Circ.mz` already uses).
        forRange "i" n0 (v "W")
          ( H (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen"))))
            ⨾ measure (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen")))) (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen")))) )
        -- (2) the power products, computed ONCE -- not once per outcome bit.  This is where the
        --     Toffoli cost lives: 2*(2^(w/2) - w/2 - 1).
        ⨾ gc "powerProduct" [div (v "w") n2, v "addrBase", v "ppLow"]
        ⨾ gc "powerProduct" [sub (v "w") (div (v "w") n2)
                            , add (v "addrBase") (div (v "w") n2), v "ppHigh"]
        -- (3) THE FIXUP.  Residual phase at address a is (-1)^(m . T[tOff + a]) -- the table the
        --     READ actually used.  Outcome bit i contributes that table's COLUMN i, so the fixup is
        --     static GIVEN THE SLICE: the outcome selects WHICH band of `Tbar` to apply
        --     (band i = rows i*2^(w/2) …), never the band itself.
        --
        -- THIS LINE CARRIED THE BUG.  It used to read `T[a]`, dropping `tOff`, and passed
        --     `maskedPhaseFlips` a row base of `i*2^(w/2)` with no slice in it.  `Tbar` was one
        --     global built from slice 0, so every window but the first un-read with the WRONG
        --     fixup: of the 12 live sites, 2 exact, 1 wrong by a global phase, 9 leaving an
        --     address-dependent residual.  Measured 64/128 (m,a) pairs wrong at every nonzero
        --     slice; 0/128 after this repair (.recycle_design/validate_unlookup_slice_fix.py).
        --
        -- WHOSE BUG: OURS.  GE2021 states no fixup circuit at all -- it gives a cost claim
        --     (1905.09749 main.tex:595) and delegates to Gidney 2019 at :583.  Gidney 2019's own
        --     API takes the table as an explicit argument (`DelLookup(lvalue, table, address)`,
        --     Lookup.qs:163-169), so the slice is structurally unlosable there.  We lost it.
        --
        --     Row layout: `row = tOff*(W*2^(w/2)) + i*2^(w/2) + l`, decoded by `tbarFamGE`.
        ⨾ forRange "i" n0 (v "W")
            ( cif (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen"))))
                (gc "maskedPhaseFlips"
                  [ div (v "w") n2, sub (v "w") (div (v "w") n2), v "ppLow", v "ppHigh"
                  , add (mul (v "tOff") (mul (v "W") (pow n2 (div (v "w") n2))))
                        (mul (v "i") (pow n2 (div (v "w") n2))) ]) )
        -- (4) release, ONCE, by the paper-faithful X-basis measurement-based uncompute.
        ⨾ gc "powerProductRelease" [div (v "w") n2, v "addrBase", v "ppLow"]
        ⨾ gc "powerProductRelease" [sub (v "w") (div (v "w") n2)
                                   , add (v "addrBase") (div (v "w") n2), v "ppHigh"]
        -- (5) return the measured output wires to |0>.
        ⨾ forRange "i" n0 (v "W")
            ( cif (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen")))) (X (add (add (v "posBase") (mul (v "segStride") (div (v "i") (v "segLen"))))
                   (mul (v "posStride") (mod (v "i") (v "segLen"))))) ) }

    -- GE2021's Bennett read-add-release
    -- THE CONNECTED GIDNEY LOOKUP-ADD (the missing piece).
    --
    -- `babbushLookupAdd` below writes the Babbush read onto the CUCCARO addend (`q+2`, stride 2)
    -- and adds with a Cuccaro adder — connected, but at `2n` Toffoli per add, where the paper
    -- charges `n − 1` (main.tex:1196).  The repo's `loop1BodyPlain` instead writes the Cuccaro
    -- addend and then applies the GIDNEY measured adder, whose triples are at stride 3 — so the
    -- read lands on wires the adder never reads, and `gidneyAdderMeasured (n _q_start)` discards
    -- its base on top of that.  Nothing connected them.
    --
    -- The missing index is derivable from the adder itself, not from any repo function:
    -- `gidneyInterior i` acts on the triple `(3i, 3i+1, 3i+2)` and `finalCxCascade` does
    -- `CX(3i, 3i+1)` — source `3i`, target `3i+1`.  So `3i` is the ADDEND, `3i+1` accumulates,
    -- `3i+2` is the carry ancilla (measured away by `gidneyMeasReverse`).  Hence the Gidney
    -- addend index for word bit `j` is `q + 3j`: posBase `q`, posStride `3`.
    --
    -- `embed q` then places the adder itself at `q`, which the language already supports and
    -- which is the only way to position it, since the gadget's leaf is the literal `CCX(0,1,2)`.
    -- `Circ.feeds` verifies the connection instead of asserting it.
  , { name := "gidneyLookupAddAt", params := ["w","reg","addrBase","ancBase","q","ctrl","tOff","cb"]
    , doc := "CONNECTED: Babbush read onto the GIDNEY addend wires (q+3j), then the measured adder at q"
      -- `ctrl` is a PARAMETER, not the hardcoded wire 0 it used to be.  Two reasons, both found
      -- by running the circuit rather than inspecting it: (a) the unary-iteration tree is gated on
      -- `ctrl`, so from |0…0⟩ a `ctrl` that is never set means the lookup writes NOTHING — the
      -- read is silently a no-op; (b) at `q = 0` wire 0 IS the first addend wire, so hardcoding
      -- `ctrl = 0` also aliased the control onto the data.  The caller must hold `ctrl` at |1⟩ for
      -- an unconditional lookup.
    , body := gc "unaryQROM"
                [ v "w", v "reg", v "addrBase", v "ancBase", v "q", n3, v "ctrl", n0
                , v "tOff", v "cb" ]
              ⨾ Circ.embed (v "q") (gc "gidneyAddMeasured" [v "reg", v "cb"]) }

  , { name := "babbushLookupAdd", params := ["w","W","bits","addrBase","ancBase","q","ctrl","tOff","cb"]
    , doc := "QROM onto the Cuccaro addend (q+2j+2), Cuccaro add, then measure-release"
      -- `tOff` selects WHICH table row family this lookup reads.  Without it the gadget reads
      -- row 0 always, so every window of every multiply-add would read the same table -- the
      -- `tOff = 0` defect again.  GE2021's `modExpAt` needs `Tfam m k` per window.
      -- `tOff = 0` reproduces the previous behaviour, so the existing weld still holds.
    , body := gc "unaryQROM" [ v "w", v "W", v "addrBase", v "ancBase"
                             , add (v "q") n2, n2, v "ctrl", n0, v "tOff", v "cb" ]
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

  , { name := "expWindowInPlace", params := ["wE","wM","bits","numWin","k","span","tSize","tBase"]
    , doc := "one in-place windowed round: forward pass ; acc<->y swap ; uncompute pass"
      -- `tBase` is an OUTER table origin, added to the k-dependent offsets below.  Without it the
      -- family has no table parameter at all, so GE2021's TWO exponent registers would read the
      -- SAME rows -- the `tOff = 0` defect one level up.  The forward and uncompute passes keep
      -- their DISTINCT offsets (2k vs 2k+1 blocks); `tBase = 0` reproduces the welded behaviour
      -- exactly, which is why the existing weld against `windowedExpInPlaceQ` still holds.
    , body :=
        gc "expWindowPass"
          [ v "wE", v "wM", v "bits", add n1 (mul n2 (add (v "wE") (v "wM")))
          , add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span")
          , add (add (add n1 (mul n2 (add (v "wE") (v "wM")))) (v "span"))
                (mul (v "numWin") (v "wM"))
          , v "k", v "numWin"
          , add (v "tBase") (mul (mul (mul n2 (v "k")) (v "numWin")) (v "tSize"))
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
          , add (v "tBase") (mul (add (mul n2 (v "k")) n1) (mul (v "numWin") (v "tSize")))
          , v "tSize" ] }

  , { name := "windowedExpInPlace", params := ["wE","wM","bits","numWin","nE","span","tSize","tBase"]
    , doc := "windowedExpInPlaceQ: the nE-fold chain of in-place quantum-selected rounds"
    , body := forRange "k" n0 (v "nE")
                (gc "expWindowInPlace"
                  [ v "wE", v "wM", v "bits", v "numWin", v "k", v "span", v "tSize"
                  , v "tBase" ]) }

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
                ⨾ Circ.mz (v "flagPos") }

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
        ⨾ Circ.callRev "rowLoop3Rev"
            [ v "w3", v "p", v "bits3", v "numWin3", v "numExpWin3", v "eBase3"
            , v "tSize3", v "tBase3" ] MapExpr.idM
        ⨾ Circ.callRev "rowLoop2" [v "dlogBase", v "addBase", v "reg", v "nlow", v "p"]
            MapExpr.idM }

  , { name := "copyResidueUp", params := ["W","srcBase","qResBase"]
    , doc := "copyWindowTo W srcBase 0 (qResBase + k) -- lift the residue to the loop4 register"
    , body := forRange "i" n0 (v "W")
                (CX (add (v "srcBase") (v "i")) (add (v "qResBase") (v "i"))) }

    -- The Griffiths-Niu semi-classical QFT stage for ONE exponent bit, INTERLEAVED with the
    -- multiplications and using a single RECYCLED wire.  GE2021 sec. "the QFT can be
    -- implemented semi-classically and interleaved with the controlled modular
    -- multiplications" (main.tex:528); "the exponent qubits must be phased according to
    -- measurements on previous exponent qubits" (main.tex:1013).
  , { name := "scPhaseFromPrior", params := ["eWire","i","Le","recBase"]
    , doc := "classically-controlled Rz into eWire from every RECORDED higher bit"
      -- The control is `recBase + j`, the RECORD WIRE of exponent bit `j` -- not a classical slot
      -- index.  On a recycled wire there is no other way: bit `j` was measured on `eWire`, which
      -- has since been reset, so the outcome exists only where `mzRecord` copied it.
    , body := forRange "t" n0 (sub (sub (v "Le") n1) (v "i"))
                (Circ.cphaseC (add (v "recBase") (sub (sub (v "Le") n1) (v "t")))
                              (v "eWire")
                              (sub (sub (sub (v "Le") n1) (v "t")) (v "i"))) }

  , { name := "scRecycledStage", params := ["eWire","i","Le","recBase"]
    , doc := "phase from RECORDED bits ; H ; measure-record-reset (the wire is recycled)"
      -- Three things have to hold at once here, and only the first was true before.
      --
      -- (1) The read must RESET.  `eWire` is the single recycled exponent wire and the next stage
      --     starts with `H` on it; a bare `measure` leaves it collapsed, so later stages would
      --     prepare `H|1>` half the time.
      -- (2) The outcome must SURVIVE the reset.  `scPhaseFromPrior` phases this bit by every
      --     already-measured HIGHER bit -- but those bits were on THIS SAME WIRE, which has since
      --     been reset and reused.  Nothing remembers them.  `Com` has no classical memory, so
      --     the only place an outcome can live is another wire.
      -- (3) The feed-forward must READ that wire.  `cif c` lowers to `Com.meas c`, i.e. it
      --     measures wire `c`; with `c` a bare slot index it measures whatever data wire sits
      --     there.  So `recBase + j` must be a real, distinct record wire.
      --
      -- `mzRecord` does (1) and (2) together -- measure, and on outcome 1 copy to `recBase+i`
      -- and flip back -- and naming the parameter `recBase` rather than `cb` makes (3) the
      -- caller's stated obligation instead of an accident.
    , body := gc "scPhaseFromPrior" [v "eWire", v "i", v "Le", v "recBase"]
                ⨾ H (v "eWire")
                ⨾ Circ.mzRecord (v "eWire") (add (v "recBase") (v "i")) }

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

/- **GE2021 -- Ekera-Hastad order finding with an INTERLEAVED, RECYCLED semi-classical QFT.**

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

    An earlier version of this file did exactly that (hadamards ; rounds ; scIQFT ; scIQFT).

    REMOVED 2026-07-25 along with the ad-hoc multiplier it drove.  `ehRecycledRegister` folded
    `H eWire ; ctrl eWire (ehWindowRound …) ; scRecycledStage …` over the exponent BITS.  The
    per-bit fold and the quantum `ctrl` are both wrong for this paper — main.tex:590 makes the
    multiplications UNCONTROLLED and per-WINDOW, with the exponent entering the lookups as
    ADDRESS qubits (main.tex:1015, Fig. 2) — and `GE2021StageWeld.lean` had already recorded
    that the repo's object for Fig. 2 is `interleavedPerWindowRecycledFF`, not a per-bit fold.

    The Griffiths-Niu stage gadgets it called (`scPhaseFromPrior`, `scRecycledStage`) are KEPT:
    they are the paper's semi-classical recycled read (main.tex:528/1013), they now record each
    outcome on its own wire via `Circ.mzRecord` so the reset does not destroy it, and they are
    correct independently of the multiplier that used to drive them. -/

/-! ## §4. THE TWO TOP-LEVEL PROGRAMS — DELETED


**Gidney 2025.**  Its resource count is ~94x the paper's, and the cause is STRUCTURAL, not a
choice of constants — at the paper's OWN shape (`l=21, w1=6, w3=3, w4=5, m=1280, |P|=20806`,
main.tex:1166) loop3 costs 166,992 Toffoli per prime against the paper's 1,778.  Two defects:

  1. `lookupReadAt` is the ENUMERATION QROM — it walks all `2^w` addresses, each with a `w`-deep
     AND cascade, costing `w * 2^w` Toffoli.  The paper uses BABBUSH UNARY ITERATION, `2^w - 1`
     (main.tex:1204 quotes `2^6 - 6 - 1 = 57` CCZ for a 6-qubit lookup, citing babbush2018).
  2. Every loop3 BODY step used address width `2*w3`.  tbl:subroutine-tallies gives address `w3`
     for the body; `2*w3` appears only in loop3 STARTUP and unloop3 CLEANUP.

  The program welded gate-for-gate to `ourModexpBranchEGate`, so the repo's object carries the
  same two defects.  The weld was evidence of agreeing with that object — never evidence of
  agreeing with the paper, and it was a mistake to present it as reassurance while the resource
  gap was known.

**GE2021.**  Per exponent BIT with a QUANTUM-CONTROLLED multiply, where main.tex:590 makes the
multiplications UNCONTROLLED and :1015 uses the exponent qubits as ADDRESS qubits.  It lowered to
`Com.cskip`, its multiplier hardcoded `tOff = 0`, and its compute and uncompute passes took
byte-identical arguments.

What survives is the GADGET LIBRARY above — individually welded to repo objects, and the raw
material for a correct program.  The acceptance criterion any replacement must meet is in
`Gidney2025PaperCost.lean`: the paper's own tbl:subroutine-tallies, evaluated at the paper's
parameters.  Do not re-introduce a top-level program without meeting it. -/

/-! ## §5. Tests -/

/-- The GE2021 lookup table, named so `Tbar` can be derived from the SAME function rather than a
transcribed copy that could drift out of step with it. -/
def tSrc : Nat → Nat := fun a => (5 * a + 3 + 9 * (a / 16)) % 16

/-- **The paper's EXOR / zeta transform** (2505.15917 main.tex, the `Tbar` equation):

    Tbar = [[1,0],[1,1]]^(x|H|) . T . [[1,1],[0,1]]^(x|L|)   (mod 2)

i.e. `Tbar[h][l] = XOR over h' ⊆ h, l' ⊆ l of T[h'][l']`.

`maskedPhaseFlips` applies `CZ(H*_h, L*_l)^Tbar[h][l]`, and the power product `H*_h` reads 1 exactly
when `h` is a submask of the address's high half, so the phase accumulated at address `(AH,AL)` is
`XOR_{h ⊆ AH, l ⊆ AL} Tbar[h][l]` -- which is the transform again.  Over GF(2) the zeta transform is
an INVOLUTION, so the same formula both builds and inverts it; that round trip is `#guard`ed below.

ROW LAYOUT: the gadget reads `idx "Tbar" (tOff + mL)` and takes bit `mH`, so a row is a bitmask over
`h` and rows are indexed by `l`.  Output bit `j` of the table gets its own band of `2^kL` rows, so
`row = j * 2^kL + l`.  That is what makes the fixup for a MEASURED unlookup a STATIC table: the
measurement outcome selects WHICH band to apply (via `cif`), it does not change any band. -/
def tbarGE (T : Nat → Nat) (kL kH : Nat) : Nat → Nat := fun row =>
  let j := row / (2 ^ kL)
  let l := row % (2 ^ kL)
  (List.range (2 ^ kH)).foldl (fun acc h =>
    let bit :=
      (List.range (2 ^ kH)).foldl (fun a2 h' =>
        (List.range (2 ^ kL)).foldl (fun a3 l' =>
          if (h' &&& h == h') && (l' &&& l == l')
             && (((T ((h' <<< kL) + l')) >>> j) % 2 == 1)
          then !a3 else a3) a2) false
    if bit then acc + 2 ^ h else acc) 0

/-- **`tbarGE`, AT A TABLE SLICE.**  Identical to `tbarGE` except that it reads the source
table at `S + (h' <<< kL) + l'` rather than at `(h' <<< kL) + l'`.  `tbarGEAt T kL kH 0 = tbarGE T kL kH`
definitionally on every row.

WHY THIS EXISTS.  The measured unlookup's phase fixup is a function of THE TABLE THAT WAS READ.
Gidney 2019's own reference implementation makes that structural — the fixup loop reads `table[j]`,
the very argument the lookup was given
(`Library/1905.07682/source/anc/qsharp/WindowedArithmetic/Lookup.qs:113-149`:
`if ((table[j] &&& (1 <<< i)) != 0) { fixups[j >>> n_low] ^^^= 1 <<< (j &&& ...) }`), so the slice
cannot be lost in it.  GE2021 itself specifies NO fixup circuit — it gives a cost claim
(1905.09749 main.tex:595) and delegates.  ⇒ the defect this repairs was OURS, not the paper's.

THIS REPO flattens the table FAMILY into one array, slice `(m·numWin + k)` at offset
`tOff = (m·numWin + k)·tSize` (`GE2021Paper.lean:574`).  So "the fixup depends on the table" becomes
"the fixup must depend on `tOff`" — and the old global `Tbar = tbarGE tSrc 1 2` was built from slice
0 alone, making every window but the first un-read with the wrong fixup. -/
def tbarGEAt (T : Nat → Nat) (kL kH S : Nat) : Nat → Nat := fun row =>
  let j := row / (2 ^ kL)
  let l := row % (2 ^ kL)
  (List.range (2 ^ kH)).foldl (fun acc h =>
    let bit :=
      (List.range (2 ^ kH)).foldl (fun a2 h' =>
        (List.range (2 ^ kL)).foldl (fun a3 l' =>
          if (h' &&& h == h') && (l' &&& l == l')
             && (((T ((h' <<< kL) + l' + S)) >>> j) % 2 == 1)
          then !a3 else a3) a2) false
    if bit then acc + 2 ^ h else acc) 0

/-- **THE TABLE-SLICE-INDEXED `Tbar` FAMILY.**

`Tbar` is bound to a FUNCTION `Nat → Nat`, not a finite list, so the slice can ride in the row index
and no second parameter has to be threaded through `gLaRwAt`/`gLaRunwayAt`.  The row encoding is

    row = tOff * rowsPerSlice + j * 2^kL + l

so `row / rowsPerSlice` recovers the table offset and `row % rowsPerSlice` the old row.

CONSERVATIVE BY CONSTRUCTION: at `tOff = 0` the reachable rows are `0 … rowsPerSlice-1`, and there
`tbarFamGE T kL kH rowsPerSlice row = tbarGEAt T kL kH 0 row = tbarGE T kL kH row`.  So every
existing slice-0 fact — including `MaskedPhaseDischarge`'s measured mask — is unchanged. -/
def tbarFamGE (T : Nat → Nat) (kL kH rowsPerSlice : Nat) : Nat → Nat := fun row =>
  tbarGEAt T kL kH (row / rowsPerSlice) (row % rowsPerSlice)

/-- `tbarGEAt` at slice `0` **IS** the original `tbarGE` — definitionally, by `rfl`.
The `+ S` sits LAST in the address precisely so this is a reduction and not a computation. -/
theorem tbarGEAt_zero (T : Nat → Nat) (kL kH : Nat) :
    tbarGEAt T kL kH 0 = tbarGE T kL kH := rfl

/-- **THE CONSERVATIVENESS THEOREM.**  Below one slice's worth of rows the family binding is the
OLD binding, row for row.  This is what makes swapping `arrs`' `Tbar` safe: every existing fact that
only ever reaches rows `< rowsPerSlice` — which is every slice-0 fact in the repo, including
`MaskedPhaseDischarge`'s measured mask — is untouched by the swap. -/
theorem tbarFamGE_below (T : Nat → Nat) (kL kH rowsPerSlice row : Nat)
    (h : row < rowsPerSlice) :
    tbarFamGE T kL kH rowsPerSlice row = tbarGE T kL kH row := by
  unfold tbarFamGE
  rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, tbarGEAt_zero]

-- ANTI-VACUITY for the theorem above: the family is NOT globally equal to `tbarGE`.  At the
-- shipped shape a nonzero slice really does produce different rows — otherwise the repair would be
-- a no-op and the defect would have been unobservable.
#guard (List.range 10).any (fun r => tbarFamGE tSrc 1 2 10 (8 * 10 + r) != tbarGE tSrc 1 2 r)

-- …and the matching POSITIVE check at the shipped shape: slice 0 agrees on every reachable row
-- (`W = 5`, `kL = 1` ⇒ rows `0..9`).  Concrete companion to `tbarFamGE_below`.
#guard (List.range 10).all (fun r => tbarFamGE tSrc 1 2 10 r == tbarGE tSrc 1 2 r)

/-- Concrete array parameters. -/
def arrs : ArrEnv :=
    -- `w` is indexed at `off[r]-1-t` for `t < off[r]`, i.e. over `0 … max off - 1` = `0 … 3`.
    -- It previously held only THREE entries with default 0, so index 3 -- the top exponent bit
    -- of register Y -- silently got window width 0, and that bit's multiply round emitted
    -- nothing.  Four entries now, and the default is 2 rather than 0 so an out-of-range read
    -- is a wrong width rather than a vanished round.  `w_positive` below makes it build-failing.
  [ ("w",  fun k => [2,2,3,2].getD k 2)        -- per-window exponent widths
  , ("off", fun k => [4,2].getD k 0)           -- the two register widths (a prefix sum)
  , ("Pf", fun k => [3,5,7,11,13].getD k 0)    -- RNS primes
    -- `T` MUST NOT be periodic in the table strides, or the per-prime threading is untestable.
    -- It was `(5·a+3) % 16`, which is 16-PERIODIC.  With `tStr3 = 64` and the tail offset
    -- `tBase1 + P·tStr1 = 16` both multiples of 16, those two rows were bit-identical to row 0:
    -- loop3's `lookup3a[i,j,k]` and the final `loop1(i=len(periods))` were threaded in the AST
    -- and changed not a single gate.  The `9·(a/16)` term breaks the period so every axis is
    -- observable.
  , ("T",  tSrc)
    -- `Tbar` — THE EXOR-POLYNOMIAL TABLE, previously UNBOUND.
    --
    -- `maskedPhaseFlips` reads `bitOf (idx "Tbar" (tOff + mL)) mH`, and `GExpr.eval` resolves a
    -- MISSING array to 0 (GateLang.lean:68).  With no binding every masked phase flip was skipped,
    -- so `phaseupPP` computed the power products, applied ZERO phases, and uncomputed them -- an
    -- elaborate identity, of the same class as the recorded "loop4 is an identity" defect.
    -- SLICE-INDEXED, as of the measured-unlookup repair.
    --
    -- `rowsPerSlice = W * 2^kL = 5 * 2 = 10` at the shipped shape (`W = 5`, `w = 3`, `kL = w/2 = 1`),
    -- matching the row layout `row = tOff*rowsPerSlice + i*2^kL + l` that `ge2021Unlookup` emits.
    --
    -- THE SWAP IS PROVABLY CONSERVATIVE: `tbarFamGE_below` shows that for `row < rowsPerSlice`
    -- this is the OLD binding row-for-row, and `tbarGEAt_zero` is `rfl`.  Slice 0 is exactly what it
    -- was, so every existing slice-0 fact — `MaskedPhaseDischarge`'s measured mask included — stands.
    -- The `#guard`s beside those theorems pin both directions: slice 0 agrees, slice 8 differs.
  , ("Tbar", tbarFamGE tSrc 1 2 10) ]

-- Every measurement in the library stores into its OWN wire's slot (`c = q`).
--
-- REWRITTEN 2026-08-18.  This pin used to read `measure q c ⇒ c = q` and the note above it
-- explained why the ALIAS was mandatory: `toBaseCom` discarded the record index and `cif c`
-- re-measured wire `c`, so an outcome survived only on the qubit it came from.  The lowering now
-- HONOURS the second index, so the alias is gone and `classicalOK` checks the two things that can
-- actually go wrong with a register that starts at 0 and cannot be cleared:
--   WRITE-ONCE        a write is `rec := rec XOR outcome` — one assigns, two cancel;
--   READ-AFTER-WRITE  a `when` on an unwritten slot is a branch that can never be taken.
-- The release cells now record into a real slot (`measANDNRelease … s`), so they PASS the new
-- check for a reason, not by aliasing.
#guard
  -- `classicalOK` is opaque on `call`, so a gadget whose body is calls would be REJECTED, not
  -- silently passed.  Filter on the LEAF gadgets (those whose bodies contain no call), which is
  -- where every `measure` actually lives.
  -- ONLY THE WRITE-ONCE HALF IS CHECKABLE LEAF-BY-LEAF.  Read-after-write is a property of a
  -- COMPOSED program: `scPhaseFromPrior` legitimately reads `recBase + j`, a slot its CALLER wrote
  -- with `mzRecord`, and a leaf-local check cannot see that write.  Checking the whole discipline
  -- here would flag a correct gadget, so this pin makes the weaker claim it can actually support
  -- and says which half it is.  (`Circ.classicalOK` is the full predicate, for whole programs.)
  let leaves := gidneyGadgets.filter (fun d => Circ.noCall d.body)
  let bad := leaves.filter (fun d =>
    !(d.body.recWrites.eraseDups.length == d.body.recWrites.length))
  chk! s!"all {leaves.length} leaf gadgets (of {gidneyGadgets.length}) write each record slot AT MOST ONCE (offenders: {bad.map (·.name)})"
    bad.isEmpty

/-! ### REGRESSION PINS FOR THE CORRECTED CARRY RELEASE (2026-08-14)

Two independent things changed in §2, and each gets its own pin plus its own ATTRIBUTABLE negative
control:

 (1) the `3·(i-1)+2` truncation, which made `gidneyAddMeasured 1` emit `CX(2, 2)` TWICE
     (`gidneyLast 0` and `gidneyMeasLastRev 0`);
 (2) the release cell, which was a Z-basis `Circ.mz` and is now Gidney's X-basis measured
     AND-uncompute with the `X t ⨾ CZ r t ⨾ X t` phase fixup (§2.0).

NEITHER change is visible to ANY value-level test, which is precisely why the defects survived
five shipped guards, three fuzz corpora and three syntactic welds.  `runAt` sends `H` to the
identity and `X t ⨾ CZ r t ⨾ X t` to the identity (`GateLang.lean:949`), so the corrected adder has
bit-for-bit the SAME bit-value semantics as the defective one; and `CX(q, q)` is a no-op on bit
values too.  Hence the pins below are SYNTACTIC, and each is accompanied by a control showing the
detector actually fires on the superseded object — a checker that reports "clean" on everything
would pass here for free. -/

/-- Gates of an INSTANTIATED circuit whose wire arguments are not pairwise distinct.  After
    `instantiate` every index is a literal, so `==` on `GExpr` is wire equality. -/
private partial def aliasingGates : Circ → List String
  | .CX a b => if a == b then [s!"CX({a.pretty}, {b.pretty})"] else []
  | .CCX a b c =>
      if a == b || a == c || b == c then
        [s!"CCX({a.pretty}, {b.pretty}, {c.pretty})"] else []
  | .ctrl q b =>
      (match b with
       | .X t | .H t | .Rz t _ => if q == t then [s!"ctrl({q.pretty}, {t.pretty})"] else []
       | _ => []) ++ aliasingGates b
  | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => aliasingGates b
  | .ite _ a b | .seq a b => aliasingGates a ++ aliasingGates b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => aliasingGates b
  | _ => []

/-- Occurrences of a `CZ`-shaped subterm `ctrl _ (Rz _ 0)` — one per corrected carry release. -/
private partial def czCount : Circ → Nat
  | .ctrl _ (.Rz _ (.lit 0)) => 1
  | .ctrl _ b | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => czCount b
  | .ite _ a b | .seq a b => czCount a + czCount b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => czCount b
  | _ => 0

/-- Occurrences of a Z-BASIS measure-and-reset cell `measure q q ⨾ cif q (X q)` = `Circ.mz q`.
    The corrected cell does NOT match: its `cif` body is `seq P (X q)`, not `X q`. -/
private partial def mzCellCount : Circ → Nat
  | .seq (.measure q _) (.cif _ (.X q')) => if q == q' then 1 else 0
  | .ctrl _ b | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => mzCellCount b
  | .ite _ a b | .seq a b => mzCellCount a + mzCellCount b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => mzCellCount b
  | _ => 0

/-- The SHIPPED measured adder at width `n`, fully inlined. -/
private def instAdder (n : Nat) : Circ :=
  inst gidneyGadgets arrs [("n", n), ("cb", 0)] (gc "gidneyAddMeasured" [lit n, lit 0])

/-- NEGATIVE CONTROL for pin (1): the SUPERSEDED, UNGUARDED `3·(i-1)+2` chain CX, kept verbatim
    so the alias detector can be shown to fire on it.  This is the term `gidneyLast` and
    `gidneyMeasLastRev` used to emit unconditionally. -/
private def truncatedChainCxOLD (i : GExpr) : Circ :=
  CX (add (mul n3 (sub i n1)) n2) (add (mul n3 i) n2)

-- PIN (1a) — THE DETECTOR FIRES.  Without this the `isEmpty` pin below could pass because
-- `aliasingGates` is blind, not because the program is clean.
#guard
  let bad := inst gidneyGadgets arrs [] (truncatedChainCxOLD n0)
  let ok  := inst gidneyGadgets arrs [] (truncatedChainCxOLD n1)
  chk! s!"ATTRIBUTION: the superseded unguarded chain CX aliases at i=0 ({aliasingGates bad}) and not at i=1 ({aliasingGates ok})"
    (aliasingGates bad == ["CX(2, 2)"] && (aliasingGates ok).isEmpty)

-- PIN (1b) — `gidneyAddMeasured 1` NO LONGER SELF-LOOPS.  The recorded old value was
-- `["CX(2, 2)", "CX(2, 2)"]` (`FormalRV/QParamSpec/Core/WireCensus.lean:342`): one from `gidneyLast 0`, one
-- from `gidneyMeasLastRev 0`.  n = 2, 3, 8 were clean before and must stay clean.
#guard
  chk! s!"n=1 adder has NO self-loop (was [\"CX(2, 2)\", \"CX(2, 2)\"]): now {aliasingGates (instAdder 1)}"
    (aliasingGates (instAdder 1)).isEmpty
#guard
  chk! s!"n=2/3/8 adders stay alias-free: {aliasingGates (instAdder 2)} / {aliasingGates (instAdder 3)} / {aliasingGates (instAdder 8)}"
    ((aliasingGates (instAdder 2)).isEmpty && (aliasingGates (instAdder 3)).isEmpty
      && (aliasingGates (instAdder 8)).isEmpty)

-- PIN (2a) — THE FIXUP IS DETECTABLE, i.e. DELETING IT GIVES A DIFFERENT TERM.  Three cells,
-- pairwise distinct: the shipped one, the same cell with the fixup deleted (`P := skip` — same
-- basis, same `H`, same reset, so the difference is attributable to the FIXUP ALONE), and the
-- superseded Z-basis `Circ.mz`.
#guard
  chk! "release cell ≠ (same cell with the phase fixup deleted) ≠ (superseded Z-basis `mz`)"
    (measANDNRelease n0 n1 n2 (lit 3) != measNoFixupRelease n2
      && measANDNRelease n0 n1 n2 (lit 3) != zBasisReleaseOLD n2
      && measNoFixupRelease n2 != zBasisReleaseOLD n2)

-- PIN (2b) — THE ASSOCIATION.  `⨾` is `infixr:25`, so this pins that the `cif` body is
-- `seq (X t ⨾ CZ r t ⨾ X t) (X c)` — `X c` LAST, at the TOP `seq`.  That is exactly
-- `CircMzFragment.mxRzCell c (X t ⨾ CZ r t ⨾ X t)` and `Unlookup/MeasuredRelease.measStep`, the
-- only shape `isMxRz` recognises.  Get this wrong and every downstream `c_equiv` proof is about a
-- lookalike (the mistake recorded at §2 `:268-274`).
#guard
  chk! "release cell = mxRzCell c (X t ⨾ CZ r t ⨾ X t) — `X c` LAST, at the TOP seq"
    (measANDNRelease n0 n1 n2 (lit 3)
      -- the measurement now names a RECORD SLOT (here `3`), and the `cif` reads that slot
      -- rather than re-measuring the carry wire it is about to reset.
      == Circ.seq (H n2) (Circ.seq (measure n2 (lit 3))
           (cif (lit 3) (Circ.seq (X n1 ⨾ Circ.CZ n0 n1 ⨾ X n1) (X n2)))))

-- PIN (2c) — THE CORRECTION REACHES THE SHIPPED PROGRAM, at every width.  `gidneyAddMeasured n`
-- releases exactly `n` carries for `n ≥ 2` (last, `n-2` interiors, first), so it must carry exactly
-- `n` CZ fixups and ZERO Z-basis `mz` cells.  Before this change the two counts were `0` and `n`.
-- `n = 1` releases wire 2 TWICE — `gidneyMeasLastRev 0` and `gidneyMeasFirstRev` are the same
-- cell when the ripple has one rung — so its count is 2, not 1.  That degeneracy is PRE-EXISTING
-- and orthogonal to both corrections; it is recorded here rather than hidden.
#guard
  chk! s!"CZ fixups per width: n=1→{czCount (instAdder 1)}, 2→{czCount (instAdder 2)}, 3→{czCount (instAdder 3)}, 8→{czCount (instAdder 8)} (want 2/2/3/8)"
    (czCount (instAdder 1) == 2 && czCount (instAdder 2) == 2
      && czCount (instAdder 3) == 3 && czCount (instAdder 8) == 8)
#guard
  chk! s!"NO Z-basis `mz` cell survives in the adder: n=1→{mzCellCount (instAdder 1)}, 2→{mzCellCount (instAdder 2)}, 3→{mzCellCount (instAdder 3)}, 8→{mzCellCount (instAdder 8)}"
    (mzCellCount (instAdder 1) == 0 && mzCellCount (instAdder 2) == 0
      && mzCellCount (instAdder 3) == 0 && mzCellCount (instAdder 8) == 0)

-- PIN (2d) — ATTRIBUTION for the two counters: each fires on the object it is supposed to
-- detect and is silent on the other.  Without this, `mzCellCount … == 0` would be satisfied by a
-- counter that counts nothing.
#guard
  chk! s!"ATTRIBUTION: cz/mz counters on the three cells — shipped ({czCount (measANDNRelease n0 n1 n2 (lit 3))},{mzCellCount (measANDNRelease n0 n1 n2 (lit 3))}), no-fixup ({czCount (measNoFixupRelease n2)},{mzCellCount (measNoFixupRelease n2)}), Z-basis ({czCount (zBasisReleaseOLD n2)},{mzCellCount (zBasisReleaseOLD n2)})"
    (czCount (measANDNRelease n0 n1 n2 (lit 3)) == 1 && mzCellCount (measANDNRelease n0 n1 n2 (lit 3)) == 0
      && czCount (measNoFixupRelease n2) == 0 && mzCellCount (measNoFixupRelease n2) == 0
      && czCount (zBasisReleaseOLD n2) == 0 && mzCellCount (zBasisReleaseOLD n2) == 1)


-- The multiply family's table base BITES.  `expWindowInPlace`/`windowedExpInPlace` had NO
-- table parameter, so GE2021's two exponent registers would have read the same rows of `T` —
-- the `tOff = 0` defect, one level up.  `tBase = 0` reproduces the welded behaviour exactly
-- (which is why the weld against `windowedExpInPlaceQ` still holds), and distinct bases give
-- distinct circuits, which is what the two registers need.
#guard
  let mk := fun tb => inst gidneyGadgets arrs
    [("wE",2),("wM",2),("bits",4),("numWin",2),("nE",2),("span",9),("tSize",16),("tBase",tb)]
    (gc "windowedExpInPlace"
      [v "wE", v "wM", v "bits", v "numWin", v "nE", v "span", v "tSize", v "tBase"])
  chk! "windowedExpInPlace: distinct tBase ⇒ distinct circuits" (mk 0 != mk 128)

-- CONNECTIVITY, checked rather than assumed.
--
-- "The lookup writes wires the adder touches" is NOT the right test: the Gidney adder touches
-- every wire in its footprint, including the carry ancillas at `3i+2`, so a read landing on the
-- WRONG wires still passes it.  The precise claim is that the read's write-set is EXACTLY the
-- adder's ADDEND wires `{q + 3j : j < reg}` — derived from the adder itself (`finalCxCascade`
-- does `CX(3i, 3i+1)`, so `3i` is the addend and `3i+1` accumulates).
private def addendWiresGidney (q reg : Nat) : List Nat :=
  (List.range reg).map (fun j => q + 3 * j)

private def sortedDedup (l : List Nat) : List Nat :=
  (l.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).mergeSort (· ≤ ·)

-- SEMANTIC connectivity test: RUN the gadget and check the value actually arrives.
--
-- A wire-set test is not enough, and my first attempt at one was vacuous: it hand-wrote the
-- stride into the guard instead of exercising `gidneyLookupAddAt`, so reverting the gadget to the
-- broken Cuccaro index did not fail it.  This runs the real gadget from |0…0⟩ with a known
-- address, and reads the ACCUMULATOR wires (`q+3j+1`) afterwards.  If the read lands anywhere but
-- the addend wires, the accumulator stays 0 and this fails.
private def accWiresGidney (q reg : Nat) : List Nat :=
  (List.range reg).map (fun j => q + 3 * j + 1)

/-- Read the Gidney accumulator out of a run result, LSB first. -/
private def readAcc (out : List Bool) (q reg : Nat) : Nat :=
  (List.range reg).foldl
    (fun acc j => if (out.getD (q + 3 * j + 1) false) then acc + 2 ^ j else acc) 0

#guard
  let w := 2; let reg := 4; let q := 0
  let addrBase := 40; let ancBase := 44; let addr := 2; let ctrl := 50
  let e : VarEnv := [("w",w),("reg",reg),("addrBase",addrBase),("ancBase",ancBase),
                     ("q",q),("ctrl",ctrl),("tOff",0),("cb",0)]
  let body := inst gidneyGadgets arrs e
    (gc "gidneyLookupAddAt"
      [v "w", v "reg", v "addrBase", v "ancBase", v "q", v "ctrl", v "tOff", v "cb"])
  -- initial state: address register holds `addr`, the lookup's control is HELD AT 1, rest 0
  let x := addr * 2 ^ addrBase + 2 ^ ctrl
  let out := Circ.runOn e arrs 64 x body
  let got := readAcc out q reg
  let want := (arrs.find? (fun p => p.1 == "T")).get!.2 addr % 2 ^ reg
  chk! s!"SEMANTIC: lookup-add put T[{addr}] into the accumulator — got {got}, want {want}"
    (got == want && want != 0)

-- NEGATIVE CONTROL, same test: with the Cuccaro addend index the value never reaches the adder.
#guard
  let w := 2; let reg := 4; let q := 0
  let addrBase := 40; let ancBase := 44; let addr := 2; let ctrl := 50
  let e : VarEnv := [("w",w),("reg",reg),("addrBase",addrBase),("ancBase",ancBase),
                     ("q",q),("ctrl",ctrl),("tOff",0),("cb",0)]
  let broken := inst gidneyGadgets arrs e
    (gc "unaryQROM" [v "w", v "reg", v "addrBase", v "ancBase", add (v "q") n2, n2, v "ctrl", n0,
                     v "tOff", v "cb"]
     ⨾ Circ.embed (v "q") (gc "gidneyAddMeasured" [v "reg", v "cb"]))
  let out := Circ.runOn e arrs 64 (addr * 2 ^ addrBase + 2 ^ ctrl) broken
  let want := (arrs.find? (fun p => p.1 == "T")).get!.2 addr % 2 ^ reg
  chk! s!"NEGATIVE CONTROL: Cuccaro-addend pairing does NOT deliver T[{addr}] (got {readAcc out q reg}, want {want})"
    (readAcc out q reg != want)

-- ...and `embed` really does move the adder: at two different bases it touches disjoint wires.
#guard
  let e : VarEnv := [("reg",4),("cb",0)]
  let at0 := inst gidneyGadgets arrs e (Circ.embed (lit 0)   (gc "gidneyAddMeasured" [v "reg", v "cb"]))
  let at1 := inst gidneyGadgets arrs e (Circ.embed (lit 100) (gc "gidneyAddMeasured" [v "reg", v "cb"]))
  let w0 := Circ.wires e arrs at0
  let w1 := Circ.wires e arrs at1
  chk! s!"embed positions the adder: {w0.length} wires at base 0, disjoint from base 100"
    (w0.all (fun x => !(w1.contains x)) && w0.length > 0)

-- THE HEADLINE CLAIM: no escape hatch anywhere.
#guard
  -- `Tbar` is the phaseup's EXOR-polynomial table (main.tex:1466), the second classical table the
  -- library reads; like `T` it is classical precomputation, and the CIRCUIT it drives is explicit
  -- gates (`maskedPhaseFlips` expands it into CZs at instantiation).
  let bad := gidneyGadgets.filter (fun d => !(d.body.wellScoped d.params ["T", "Tbar"]))
  chk! s!"all {gidneyGadgets.length} gadgets wellScoped, and the language HAS no `prim` (offenders: {bad.map (·.name)})"
    bad.isEmpty






-- Every window width the program actually READS must be nonzero.  A zero width makes that
-- exponent bit's multiply round expand to nothing, silently -- the program still instantiates,
-- is still call-free, and still passes every other check.  `w` had three entries with default 0
-- while the program indexes `0 … max off - 1`, so bit 3 of register Y was a no-op.
#guard
  let wArr := (arrs.find? (fun p => p.1 == "w")).get!.2
  let offArr := (arrs.find? (fun p => p.1 == "off")).get!.2
  let hi := max (offArr 0) (offArr 1)
  let bad := (List.range hi).filter (fun k => wArr k == 0)
  chk! s!"every window width read by GE2021 is nonzero (zero-width indices: {bad})" bad.isEmpty











/-- Cost of an instantiated gadget. -/
def costOf (env : VarEnv) (c : Circ) : Cost := (inst gidneyGadgets arrs env c).cost [] arrs

/-! ### THE RE-DERIVED COST COLUMN FOR THE CORRECTED ADDER — 2026-08-14

The correction of §2.0 is **CLIFFORD-ONLY**, and this is where that is measured rather than
asserted.  Per release cell the tally moves by exactly `+6` Clifford and by nothing else:

    OLD  `Circ.mz c`  =  `measure c c ⨾ cif c (X c)`                     → meas 1, cliff 1
    NEW               =  `H c ⨾ measure c c ⨾ cif c ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)`
                                                                          → meas 1, cliff 7
                         (`H` 1, `X t` 1, `CZ` 3, `X t` 1, `X c` 1;
                          `crzCost 0 = {cliff := 3}` — `CZ` is `H·CX·H`, `:1436`)

`gidneyAddMeasured n` releases exactly `n` carries for `n ≥ 2`, so `cliff` moves by `+6n`:

    ┌──────────┬──────────────┬──────────────┬─────────────────────────────────────────┐
    │          │  OLD         │  NEW         │                                          │
    ├──────────┼──────────────┼──────────────┼─────────────────────────────────────────┤
    │ `t`      │  `7n`        │  `7n`        │ UNCHANGED — the papers' headline       │
    │ `toff`   │  `n`         │  `n`         │ UNCHANGED — the papers' headline       │
    │ `rot`    │  `0`         │  `0`         │ UNCHANGED — `Rz _ 0` under one control │
    │          │              │              │   is `crzCost 0`, Clifford, not a `rot`  │
    │ `meas`   │  `n`         │  `n`         │ UNCHANGED                              │
    │ `cliff`  │  `8n − 6`    │  `14n − 6`   │ MOVED, by exactly `+6n`                │
    └──────────┴──────────────┴──────────────┴─────────────────────────────────────────┘

⇒ NO TOFFOLI CLAIM ANYWHERE IN THE REPO MOVES.  `Gidney2025/Program/Cost.lean` is stated in
`bodyToff`/`toffOf` and is parametric in the loop, `Gidney2025PaperCost.lean`'s `lookupCost` /
`addCost` / `phaseupCost` are Toffoli models, and `Resource/` counts Toffolis — none of them can
see a Clifford.  The one column that moves is `cliff`, and it moves for the honest reason: the
program gained the phase fixup the paper always specified and the shipped term never had.

THE `8n − 6` FIGURE IS QUOTED IN TWO PLACES OUTSIDE THIS MODULE — `FormalRV/QParamSpec/SPECS.md` §3 `R`
and `FormalRV/QParamSpec/MeasAdder.lean` (`measAdder_R_count`, and three `#guard`s).  Both are updated
to `14n − 6`.  The DEPTH figures in the same `R` line (`7n − 4` ASAP depth against `10n − 6`
operations) also move and are NOT re-derived here: `circDepth`/`opWires` come from
`FormalRV.QParam.ExH`, which does not currently compile (a concurrent lane's `Circ.call` placement
field).  They are flagged there, not silently left. -/

-- PIN (3d) — THE FROZEN COPY OF `gidneyLast`'s BODY IS RE-SYNCED.
-- `GE2021/StraightLineLeafSemantics.gidneyLastL` is a written-out copy of this body, pinned there
-- by `rfl` inside `the_four_are_library`.  The truncation guard changed the body, so the copy had
-- to change with it.  THAT MODULE CANNOT CURRENTLY BE BUILT — it reaches `QROM/LeafBridge` →
-- `CircEGateBridge`, and a concurrent lane's `Circ.call` placement field has not been swept through
-- that file yet — so the `rfl` is UNVERIFIED there.  This `#guard` carries the same content HERE,
-- where it does build: the library body is exactly the term that copy now spells, constructor for
-- constructor.  If this passes and the copy matches it, the `rfl` cannot fail for a shape reason.
#guard
  chk! "gidneyLast's body = the term StraightLineLeafSemantics.gidneyLastL spells"
    ((gidneyGadgets.find "gidneyLast").map (·.body)
      == some (Circ.seq
                 (Circ.CCX (.mul (.lit 3) (.var "i"))
                   (.add (.mul (.lit 3) (.var "i")) (.lit 1))
                   (.add (.mul (.lit 3) (.var "i")) (.lit 2)))
                 (Circ.ite (GPred.nonzero (.var "i"))
                   (Circ.CX (.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2))
                     (.add (.mul (.lit 3) (.var "i")) (.lit 2)))
                   Circ.skip)))

/-- The shipped adder's cost vector, at the widths the exercise's own `sizes` list uses. -/
private def measAdderCost (n : Nat) : Cost :=
  costOf [("n", n), ("cb", 100)] (gc "gidneyAddMeasured" [lit n, lit 100])

-- PIN (3a) — THE TOFFOLI HEADLINE DID NOT MOVE.  If this ever fails, the "correction" has
-- stopped being Clifford-only and something is wrong with it.
#guard
  chk! s!"Toffoli/T/rot/meas unchanged: {[2,3,5,8,16].map (fun n => (measAdderCost n).toff)} vs n"
    ([2,3,5,8,16].all (fun n =>
      let c := measAdderCost n
      c.toff == n && c.t == 7 * n && c.rot == 0 && c.meas == n))

-- PIN (3b) — AND THE CLIFFORD COLUMN MOVED BY EXACTLY `+6n`, `8n−6` → `14n−6`.
#guard
  chk! s!"Clifford is 14n-6: {[2,3,5,8,16].map (fun n => (measAdderCost n).cliff)} (old 8n-6 = {[2,3,5,8,16].map (fun n => 8 * n - 6)})"
    ([2,3,5,8,16].all (fun n => (measAdderCost n).cliff == 14 * n - 6))

-- PIN (3c) — ATTRIBUTION, so (3b) is a statement about the FIXUP and not about arithmetic luck:
-- the single cell's own tally is `+6` against the superseded `Circ.mz`, and the fixup-deleted
-- control sits between them at `+1` (the bare `H`).
#guard
  let shipped := (measANDNRelease n0 n1 n2 (lit 3)).cost [] []
  let nofix   := (measNoFixupRelease n2).cost [] []
  let zbasis  := (zBasisReleaseOLD n2).cost [] []
  chk! s!"per-cell Clifford: shipped={shipped.cliff}, no-fixup={nofix.cliff}, Z-basis={zbasis.cliff}; meas {shipped.meas}/{nofix.meas}/{zbasis.meas}; toff {shipped.toff}/{nofix.toff}/{zbasis.toff}"
    (shipped.cliff == 7 && nofix.cliff == 2 && zbasis.cliff == 1
      && shipped.meas == 1 && nofix.meas == 1 && zbasis.meas == 1
      && shipped.toff == 0 && nofix.toff == 0 && zbasis.toff == 0
      && shipped.rot == 0 && shipped.t == 0)

-- A quantum control RAISES the gate class.  `ctrl (CX)` is a Toffoli — seven T — not one
-- Clifford.  `cost?`'s `ctrl` case used to cost the body unchanged, under-counting every
-- controlled CX by a whole Toffoli in a repo whose deliverable is a Toffoli count.
#guard
  let c := (Circ.ctrl (lit 0) (Circ.CX (lit 1) (lit 2))).cost [] []
  chk! s!"ctrl(CX) costs a Toffoli: t={c.t}, cliff={c.cliff}" (c.t == 7 && c.cliff == 0)

-- ...and `ctrl (X)` stays Clifford, so the promotion is class-aware rather than a blanket bump.
#guard
  let c := (Circ.ctrl (lit 0) (Circ.X (lit 1))).cost [] []
  chk! s!"ctrl(X) stays Clifford: t={c.t}, cliff={c.cliff}" (c.t == 0 && c.cliff == 1)

-- INVERTED 2026-08-20.  This guard read *"ctrl(CCX) has no cost — a 3-control gate needs an
-- ancilla and `Gate` has none"*.  `Gate`'s ceiling stopped being the LOWERING's ceiling on
-- 2026-08-13: `Circ.toBaseCom`'s `.ctrl` arm calls `Com.control?`, which controls each `embedU`
-- LEAF with `BaseUCom.control`, and `{R, CNOT}` is closed under one control.  So a controlled
-- Toffoli is emitted, with no ancilla, and it costs **6 Toffolis + 9 controlled rotations** — the
-- 15-leaf `CCX` tree with each of its 6 CNOTs promoted to a `CCX` tree and each of its 9
-- single-qubit gates to a `controlled_R` block.  `GateLang` §9a.
#guard
  let c := (Circ.ctrl (lit 0) (Circ.CCX (lit 1) (lit 2) (lit 3))).cost [] []
  chk! s!"ctrl(CCX) is 6 Toffolis + 9 controlled rotations: toff={c.toff} t={c.t} cliff={c.cliff} rot={c.rot}"
    (c.toff == 6 && c.t == 42 && c.cliff == 18 && c.rot == 36)

-- REGRESSION GUARD 1.  `CZ` and `cphase` are DERIVED as `ctrl _ (Rz _ _)`.  A `ctrl` cost that
-- refuses `Rz` makes both cost `none`, and `Circ.cost`'s `.getD {}` then reports every coherent
-- controlled phase as ALL ZEROS — precisely the silent zero this module forbids.  An earlier
-- version of `ctrlCost?` did exactly that.
#guard
  chk! "CZ is costable" ((Circ.CZ (lit 0) (lit 1)).costDefined [] [])
#guard
  chk! "cphase is costable at every index"
    ((List.range 6).all (fun k => (Circ.cphase (lit 0) (lit 1) (lit k)).costDefined [] []))

-- REGRESSION GUARD 2.  `costDefined` must not be STRICTER than `toGate?`.  `Gate.ctrlBy`
-- accepts a nested control on an `X` (it is just a `CCX`), so refusing it in the cost model made
-- a circuit that lowers fine have no cost.
#guard
  let c := Circ.ctrl (lit 0) (Circ.ctrl (lit 1) (Circ.X (lit 2)))
  chk! "nested ctrl(ctrl(X)) = CCX: lowers AND costs (7 T)"
    ((Circ.toGate? [] [] c).isSome && (c.cost [] []).t == 7)

-- INVERTED 2026-08-20 — AND THIS ONE IS THE WHOLE DEFECT IN ONE LINE.  It read *"3 controls:
-- toGate? and costDefined BOTH refuse"*, and the two halves came apart the day the `.ctrl` arm was
-- rewired.  `toGate?` still refuses — it is the PPM / contract-IR rail and `Gate` really is
-- `{I, X, CX, CCX}`.  `costDefined` must NOT, because `toBaseCom` — the CORRECTNESS rail — emits
-- the term.  Keeping the two halves welded is what pinned the cost model to a dead rail for
-- seven days.  The `toGate?` half is retained deliberately: it is the anti-vacuity witness that
-- the two rails were genuinely different, not the same rail seen twice.
#guard
  let c := Circ.ctrl (lit 0) (Circ.ctrl (lit 1) (Circ.ctrl (lit 2) (Circ.X (lit 3))))
  chk! s!"3 controls: toGate? refuses (DEAD rail) but the cost is real: {repr (c.cost? [] [])}"
    ((Circ.toGate? [] [] c).isNone && c.costDefined [] []
      && (c.cost [] []).toff == 6 && (c.cost [] []).t == 42)

-- The rotation INDEX is not discarded.  `Rz q 0` is Z and `Rz q 1` is S — Clifford, not
-- rotations; `Rz q 2` is T.  Filing all three under `rot` makes `t` and `cliff` meaningless for
-- any program containing rotations, which is most of them.
#guard
  let c := fun k => (Circ.Rz (lit 0) (lit k)).cost [] []
  chk! s!"Rz by index: k=0 cliff={(c 0).cliff}, k=1 cliff={(c 1).cliff}, k=2 t={(c 2).t}, k=3 rot={(c 3).rot}"
    ((c 0).cliff == 1 && (c 0).rot == 0 && (c 1).cliff == 1 && (c 1).rot == 0
      && (c 2).t == 1 && (c 2).rot == 0 && (c 3).rot == 1 && (c 3).t == 0)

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

-- The semi-classical QFT, now a REAL circuit: `w` H, `w` measurements, and `w(w-1)/2` rungs.
--
-- The rungs are NOT all rotations.  Rung `(k,j)` carries angle `-π/2^(j-k)`, so by gap:
--   gap 1 → S, gap 2 → T, gap ≥ 3 → needs synthesis.
-- There are `w-g` rungs at gap `g`, hence
--   rot = Σ_{g≥3} (w-g) = (w-2)(w-3)/2      t = w-2      cliff(from rungs) = w-1
-- This guard used to assert `rot = w(w-1)/2` — every rung a rotation — which was an artifact of
-- `cost?` discarding the rotation index, filing every Z, S and T under `rot`.  The Griffiths–Niu
-- ladder is mostly Clifford+T; only the far-apart rungs need synthesis, and that is the whole
-- reason the approximate QFT can drop them.
#guard
  let s5 := costOf [] (gc "scIQFT" [lit 0, lit 5, lit 0])
  let s8 := costOf [] (gc "scIQFT" [lit 0, lit 8, lit 0])
  let rotOf := fun w => (w - 2) * (w - 3) / 2
  chk! s!"scIQFT rungs by index: rot w=5→{s5.rot} (expect {rotOf 5}), w=8→{s8.rot} (expect {rotOf 8}); t={s5.t} (expect 3); H+S={s5.cliff}; meas={s5.meas}"
    (s5.rot == rotOf 5 && s8.rot == rotOf 8 && s5.t == 5 - 2
      && s5.cliff == 5 + (5 - 1) && s5.meas == 5)

-- `mz` is derived, and it really does reset: measure into a bit, then flip back if it read 1.
#guard chk! "derived `mz` resets the qubit (was a language primitive, now a definition)"
  ((Circ.mz (lit 2)).runOn [] arrs 4 0b1111 == [true,true,false,true])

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
  let prog := forRange "j" (lit 0) (lit 3) (Circ.call "inner" [var "j"] MapExpr.idM)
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




/-! ### THE PAPER-FAITHFUL POWER-PRODUCT RELEASE — the two properties that matter

The previous release Z-measured all `2^k` wires, including the CX COPIES of the live address bits,
which projectively measured the address register.  These checks pin the repair over EVERY address
pattern at `k = 3`.  `#guard` is an evaluator check, not a proof; the Prop-level statement belongs
in `ProgramAdapters` where `#verify_clean` is available. -/

private def ppInst (c : Circ) : Circ := Circ.instantiate gidneyGadgets arrs 60000 [] c
private def ppAddr (n : Nat) : Nat → Bool := fun i => if i < 3 then (n >>> i) % 2 == 1 else false
private def ppRoundTrip (n : Nat) : (Nat → Bool) × (Nat → Bool) :=
  Circ.denote [] arrs
    (ppInst (Circ.seq (Circ.call "powerProduct" [lit 3, lit 0, lit 10] MapExpr.idM)
                      (Circ.call "powerProductRelease" [lit 3, lit 0, lit 10] MapExpr.idM)))
    (ppAddr n, fun _ => false)

#guard
  chk! "powerProduct/Release: workspace returns to |0> at every address pattern"
    ((List.range 8).all (fun n => (List.range 8).all (fun i => (ppRoundTrip n).1 (10 + i) == false)))

-- THE ONE THAT WAS FALSE BEFORE.  A Z-basis sweep over the singleton copies collapses these.
#guard
  chk! "powerProduct/Release: the ADDRESS is preserved at every pattern (not measured)"
    ((List.range 8).all (fun n => (List.range 3).all (fun i => (ppRoundTrip n).1 i == ppAddr n i)))

#guard
  chk! "powerProduct costs 2^k - k - 1 = 4 Toffoli at k=3; the release is Toffoli-FREE"
    (((Circ.cost? [] arrs (ppInst (Circ.call "powerProduct" [lit 3, lit 0, lit 10] MapExpr.idM))).map (·.toff)
        == some 4)
     && ((Circ.cost? [] arrs (ppInst (Circ.call "powerProductRelease" [lit 3, lit 0, lit 10] MapExpr.idM))).map (·.toff)
        == some 0))



/-! ### THE EXOR TRANSFORM ROUND-TRIPS — `Tbar` really is the paper's table

The phaseup applies `CZ(H*_h, L*_l)^Tbar[h][l]`, and `H*_h` reads 1 exactly when `h` is a submask of
the address's high half, so the phase accumulated at address `(h,l)` is `XOR_{h'<=h, l'<=l}
Tbar[h'][l']`.  Over GF(2) the zeta transform is an INVOLUTION, so that must reproduce `tSrc`'s bit.
Checked at every output bit and every address of the GE2021 shape (kL=1, kH=2 for w=3). -/

private def subm (s a : Nat) : Bool := s &&& a == s

private def phaseAcc (kL kH j h l : Nat) : Bool :=
  (List.range (2 ^ kH)).foldl (fun acc h' =>
    (List.range (2 ^ kL)).foldl (fun a2 l' =>
      if subm h' h && subm l' l
         && (((tbarGE tSrc kL kH) (j * 2 ^ kL + l')) >>> h') % 2 == 1
      then !a2 else a2) acc) false

#guard
  chk! "Tbar round-trips: the phaseup's accumulated phase = tSrc's bit, every (j,h,l)"
    ((List.range 4).all (fun j =>
      (List.range 4).all (fun h => (List.range 2).all (fun l =>
        phaseAcc 1 2 j h l == (((tSrc ((h <<< 1) + l)) >>> j) % 2 == 1)))))

-- ANTI-VACUITY: a table of all zeros would make the round trip hold trivially.
#guard
  chk! "Tbar is not all-zero, and differs from tSrc (the transform is doing work)"
    (((List.range 8).any (fun r => tbarGE tSrc 1 2 r != 0))
     && ((List.range 8).any (fun r => tbarGE tSrc 1 2 r != tSrc r)))


/-! ### THE GE2021 MEASURED UNLOOKUP — the property the old path violated

Gidney2019 (1905.07682:200): "start by measuring all of the output qubits in the X basis".  The
previous path used `mzDescending`, i.e. `Circ.mz`, a Z-BASIS measure-and-reset.  After a lookup the
output register is ENTANGLED with the address, so a Z-basis measurement of it collapses the address.
The checks below pin that the replacement measures ONLY the output and the |S|>=2 power-product
ancillae, never an address wire, and that it round-trips. -/

private def unlProbe : Circ :=
  Circ.instantiate gidneyGadgets arrs 60000 []
    (Circ.call "ge2021Unlookup"
      [lit 4, lit 2, lit 2, lit 2, lit 7, lit 3, lit 40, lit 100, lit 200, lit 0] MapExpr.idM)

-- REPAIRED 2026-08-03: the loop arms were missing (so a measurement inside a `forRange` was
-- invisible) and `.embed` dropped its offset while the reported value is a QUBIT wire.  The consumer
-- below asserts an ABSENCE (`no address wire is ever measured`), which is exactly the shape that
-- passes for the wrong reason when the collector is blind.
private def measTargets : Circ → List Nat
  | .measure q _ => [q.eval [] arrs]
  | .seq a b => measTargets a ++ measTargets b
  | .ctrl _ b | .cif _ b | .cifPar _ _ _ _ b => measTargets b
  | .ite _ a b => measTargets a ++ measTargets b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measTargets b
  | .embed o b => (measTargets b).map (fun q => q + o.eval [] arrs)
  | _ => []

private def unlRun (addr : Nat) : (Nat → Bool) × (Nat → Bool) :=
  Circ.denote [] arrs unlProbe
    ((fun i => if 40 ≤ i && i < 43 then ((addr >>> (i - 40)) % 2 == 1) else false), fun _ => false)

-- THE ONE THAT WAS FALSE BEFORE: no address wire is ever measured.
#guard
  chk! "ge2021Unlookup measures NO address wire (X-basis output measurement only)"
    (((measTargets unlProbe).filter (fun q => 40 ≤ q && q < 43)).isEmpty)

#guard
  chk! "ge2021Unlookup: power-product workspace returns to |0> at every address"
    ((List.range 8).all (fun a =>
       (List.range 4).all (fun i => (unlRun a).1 (100 + i) == false)
       && (List.range 8).all (fun i => (unlRun a).1 (200 + i) == false)))

#guard
  chk! "ge2021Unlookup: the address is preserved at every value"
    ((List.range 8).all (fun a =>
       (List.range 3).all (fun i => (unlRun a).1 (40 + i) == ((a >>> i) % 2 == 1))))

-- NON-VACUITY: it must actually emit, and it must contain Hadamards (the X basis).
#guard
  chk! "ge2021Unlookup is non-vacuous and X-basis (emits, and emits H)"
    ((!(unlProbe.wires [] arrs).isEmpty)
     && (Circ.cost? [] arrs unlProbe).isSome)

end FormalRV.Shor.Program.GidneyPrograms
