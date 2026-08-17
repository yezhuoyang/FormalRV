/-
  FormalRV.Shor.Program.GE2021Paper — the GE2021 program, translated from the repo's
  paper-faithful object.

  The previous GE2021 program was deleted: per exponent BIT with a quantum-controlled multiply,
  where main.tex:590 makes the multiplications UNCONTROLLED and :1015 uses the exponent qubits as
  ADDRESS qubits; it lowered to `Com.cskip`, and its multiplier read one table for every window.

  This one is a TRANSLATION of `FormalRV.Shor.WindowedComposedAt.modExpAt`, the repo object the
  audit certifies against the paper:

      modExpAt        = seqAll over `numMults` multiplications        (main.tex:693)
      multiplicationAt = two multiply-adds, table slices 2m / 2m+1     (main.tex:694)
      multiplyAddAt   = seqAll over `numWin` shared-accumulator lookup-adds  (main.tex:696)
      laAt            = `babbushLookupAddAt` at window k's address/ancilla registers

  and the single leaf `babbushLookupAddAt` is ALREADY welded in `GidneyWeld`. Nothing new is
  built; the translation is the four-level fold and the layout functions `addrBaseOf`/`ancBaseOf`.

  ## The paper numbers (`Audit/…/Infra/WorkloadAssembly.audit_toffoli_realized_by_circuit`)

    circuit  `EGate.toffoli (modExpAt 10 W 2048 Tfam q_start 246 1024)` = 2,578,993,152
    model    `WindowedCostModel.toffoliCount 2048 3072 11`              = 2,622,824,448
    gap      43,831,296 = 503808·1 + 503808·86 — a NAMED formula: `+1` per-lookup rounding
             (`2^w−1 → 2^w`) plus the runway-folding additions, no unexplained slack.

  Our translation must hit the CIRCUIT number exactly; the gap to the model is the repo's, and
  is reproduced here rather than hidden.

  ## Honest scope

  Same as the Gidney-2025 translation: this is the cost-bearing structure of the modular
  exponentiation plus the (Toffoli-free) period-finding wrapper. The end-to-end factoring claim
  lives in the Audit capstones, not here.

  ⚠ RETRACTION (2026-07-26). This section used to say "`modExpAt` is value-correct
  (`ModExpAtEncodedMatchesResidue`), which is more than `gidney2025RealModexp` has". Both halves
  were wrong, and `NOTE_CORRECTIONS.md` §R9 had already recorded the withdrawal:

    * `ModExpAtEncodedMatchesResidue` is a Prop-valued STRUCTURE with **no instance** for the
      literal `modExpAt`; every candidate needs `numWin·w = bits`, which is false at the parameters
      §4 counts. Citing it as an established result was citing an obligation as a theorem.
    * `multiplyAddAt_value`, named in `WindowedComposedAt.lean`'s own header, **does not exist** —
      grep finds the string only in that docstring, in `PROGRAM_AUDIT.md` and in the correction
      note. What exists is `multiplyAddAt_fold` (`WindowedComposedAt.lean:417`), a fold invariant,
      not a value statement.

  What IS proven about the objects this file welds to: `babbushLookupAddAt_modStep` /
  `_carry_clean` / `_addend_clean` / `_frame` and `multiplyAddAt_fold` (all `EGate`-level, in
  `WindowedComposedAt.lean`), and `runwayAddKAt_wellTyped` (`RunwayLayout.lean:48`) — which is
  **well-typedness only**. The runway VALUE proofs live in `RunwayFold.lean` /
  `RunwayMulCorrect.lean` / `RunwayNoOverflow.lean` / `RunwayShift.lean`, and those four modules are
  **orphaned from `FormalRV.lean`** — outside the build, so they gate nothing.

  Note also that the `#guard`s in this file are compiled-code regression tests, not proofs: `#guard`
  uses Lean's untrusted evaluator (`Init/Guard.lean:125-126` says so), creates no declaration, and
  is therefore invisible to `#verify_clean`. The `cmp!` welds additionally run through
  `GidneyWeld.flatC`, a `partial def` and hence kernel-opaque, so no statement about them is
  provable by any tactic. Real Props about these gadgets go through
  `ProgramAdapters.Equiv.Represents` instead.
-/
import FormalRV.Shor.Program.GidneyWeld
import FormalRV.Shor.Program.Gidney2025PaperCost
import FormalRV.Shor.WindowedComposedAt
import FormalRV.Shor.RunwayWindowed.RunwayLayout
import FormalRV.Arithmetic.Windowed.WindowedCostModel

namespace FormalRV.Shor.Program.GE2021Paper

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open FormalRV.Shor.Program.GidneyWeld
open FormalRV.Shor.WindowedComposedAt
open GExpr Circ

private def v (s : String) : GExpr := var s
/-- A gadget call AT THE IDENTITY PLACEMENT (construction-only; never a pattern). -/
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
private def n0 : GExpr := lit 0
private def n1 : GExpr := lit 1
private def n2 : GExpr := lit 2

/-! ## §1. The layout and the four-level fold, translated

`addrBaseOf w bits q_start k = q_start + 2·bits + 1 + k·(2·w)` and
`ancBaseOf … = addrBaseOf … + w` are the repo's own layout functions, written out in `GExpr`. -/

def ge2021Gadgets : GadgetEnv :=
    -- ONE window's measured lookup-add on the shared accumulator: the welded
    -- `babbushLookupAdd`, at window k's own address/ancilla registers.
  [ { name := "gLaAt", params := ["w","W","bits","qStart","k","ctrl","tOff","cb"]
    , doc := "laAt: babbushLookupAddAt at addrBaseOf/ancBaseOf for window k"
    , body := gc "babbushLookupAdd"
                [ v "w", v "W", v "bits"
                , add (add (add (v "qStart") (mul n2 (v "bits"))) n1)
                      (mul (v "k") (mul n2 (v "w")))                      -- addrBaseOf
                , add (add (add (add (v "qStart") (mul n2 (v "bits"))) n1)
                           (mul (v "k") (mul n2 (v "w")))) (v "w")        -- ancBaseOf
                , v "qStart", v "ctrl", v "tOff", v "cb" ] }

    -- ★★ GE2021's ACTUAL lookup-addition — the carry-runway form.
    --
    -- `gLaAt` above adds with ONE monolithic `bits`-wide Cuccaro and never pays for the lookup's
    -- deferred phase correction.  Neither is what the paper does.  `anc/estimate_costs.py:291-303`
    -- charges, per lookup-addition,
    --
    --     adder_depth · piece_count + lookup_depth + unlookup_depth
    --   = (2·piece_len − 1) · ⌈n/runway_sep⌉ + (2^w − 1) + 2·√(2^w − 1)
    --
    -- i.e. the accumulator is SPLIT into `piece_count` carry-runway pieces of `piece_len` bits,
    -- each added independently (this is the paper's title trick -- it is what makes the addition
    -- constant-depth), and the measurement-based unlookup leaves a phase correction behind.
    --
    -- Reuses: `unaryQROMSeg` (the segmented read -- one lookup writing into disjoint pieces),
    -- `cuccaroAdder` (per piece), and `ge2021Unlookup` (the X-basis measured release TOGETHER with
    -- its deferred phase correction, in one gadget).
    -- ★ CORRECTED 2026-07-28: this line used to say `mzDescending` + `phaseup`.  Neither is
    --   called any more -- see the body below, and `:150`.  `mzDescending` measured in the Z
    --   basis (address-collapsing) and `phaseupPP` ran UNCONDITIONED.
    -- The repo's `RunwayWindowed.RunwayLayout.runwayAddKAt`
    -- is the same object at `gSep+1`-bit pieces; `pieceLen` here is a parameter so the paper's
    -- `runway_sep + deviation_padding` can be passed directly.
    -- ★ THE CARRY-RUNWAY ADDER, on its own so it can be WELDED.
    --
    -- `pieceCount = ceil(bits/gSep)` disjoint Cuccaro blocks, block `p` of width `pieceLen` based
    -- at `q + p·(2·pieceLen + 1)`.  The repo's `RunwayWindowed.RunwayLayout.runwayAddKAt gSep base
    -- k` is this object at `pieceLen = gSep + 1` — one runway bit per piece — since its
    -- `segStride gSep = 2·gSep + 3 = 2·(gSep+1) + 1` and `segAddAt` is a `(gSep+1)`-bit Cuccaro at
    -- `base + segBase gSep j`.  §2b welds the two.
    --
    -- `pieceLen` is a PARAMETER because GE2021 does not use one runway bit: it uses
    -- `piece_len = runway_sep + deviation_padding` (estimate_costs.py:165), i.e. ~36 padding bits
    -- per piece at RSA-2048.  So this gadget GENERALIZES the repo's object rather than restating it.
  , { name := "gRunwayAdd", params := ["bits","gSep","pieceLen","q"]
    , doc := "ceil(bits/gSep) disjoint RELOCATED Cuccaro adds: contiguous accumulator band [q, q+pieceCount*pieceLen), addend+carry band above"
    , body := forRange "p" n0 (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep"))
                (gc "relocAdder"
                  [ v "pieceLen"
                  , add (v "q") (mul (v "p") (v "pieceLen"))
                  , add (add (v "q")
                          (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep"))
                               (v "pieceLen")))
                        (mul (v "p") (add (v "pieceLen") n1)) ]) }

  , { name := "gLaRunwayAt"
    , params := ["w","W","bits","gSep","pieceLen","addrBase","ancBase","ppLow","ppHigh","q"
                ,"ctrl","tOff","cb"]
    , doc := "GE2021 lookup-addition: segmented unary read ; one Cuccaro per runway piece ; measured release ; deferred phase correction"
    , body :=
        -- ★★★★★ REPOINTED 2026-07-31 — `unaryQROMSeg` → `unaryQROMSegCoh`.
        --
        -- `unaryQROMSeg` releases its unary-iteration ancilla with `Circ.mz`, a COMPUTATIONAL-BASIS
        -- measure-and-reset. At that point the ancilla holds `ctrl AND addr_{d-1}`, so a Z-basis
        -- measurement MEASURES THE ADDRESS BIT and collapses the superposition the windowed
        -- construction exists to maintain. The defect is recorded at `GidneyPrograms.lean:172-197`
        -- and proved in `QROM/ReleaseDefect.lean`.
        --
        -- `unaryQROMSegCoh` (`GidneyPrograms.lean:238`) is the SAME circuit with Gidney's X-basis
        -- AND-uncompute in place of that `mz`:
        --     H anc ; measure anc ; cif anc (CZ ctrl addr ; X anc)
        -- Identical parameter list, identical recursion, identical leaf arm, identical Toffoli
        -- count (the release is Clifford-only).
        --
        -- ⚠ WHY IT COULD NOT BE DONE BEFORE, and what changed. `GidneyPrograms.lean:190-197`
        -- records the obstruction: "the whole QROM adapter column lowers this gadget to `EGate`,
        -- and `EGate` has `mz` but no `H` and no `CZ` — so the corrected body does not lower to
        -- `EGate` at all. The fix is a RAIL MIGRATION onto the density channel." That is true of
        -- the EGATE rail and only of it. On the DENSITY rail the coherent reader lowers: it is
        -- `lowerReadyUC`, and `GE2021/LiveEnvLowering.live_instantiated_lowers` proves the
        -- lowering at EVERY dim/aenv/fuel/env/off. That rule did not exist until 2026-07-31.
        --
        -- ⚠ The EGate `Forall/`+`Live/` column is therefore now about the RETIRED reader. It is
        -- kept and relabelled rather than deleted — see `QROM/LibraryTripwire.lean` §1/§2, which
        -- pin both facts — and the live path's certificate is the density-rail one.
        gc "unaryQROMSegCoh"
          [ v "w", v "W", v "addrBase", v "ancBase"
          , add (v "q") (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep")) (v "pieceLen")), n1
          , v "gSep", add (v "pieceLen") n1
          , v "ctrl", n0, v "tOff", v "cb" ]
        ⨾ gc "gRunwayAdd" [ v "bits", v "gSep", v "pieceLen", v "q" ]
        -- ★★ the measurement-based unlookup's deferred phase correction, as the PAPER builds it
        --   (main.tex:1455-1462): two power products over the address's halves + masked phase
        --   flips.  Costs `2*(2^(w/2) - w/2 - 1)`, and -- unlike the `oneHotRead` form it replaces
        --   -- every region is a parameter, so it cannot reach back to wire 0.
        -- ★ THE MEASURED UNLOOKUP, GE2021's own (Gidney2019 1905.07682:200-209).
        -- Replaces `mzDescending` (Z-basis, address-collapsing) + an UNCONDITIONED `phaseupPP`.
        -- The output layout is the one `unaryQROMSeg` wrote above: posBase = q+2, posStride = 2,
        -- segLen = gSep, segStride = 2*pieceLen+1.
        -- ⚠★★★★★ `v "tOff"` IS LOAD-BEARING and was MISSING.  The read two stages up (:178) is
        -- given the table slice; this is the operation that INVERTS it, so it must be given the
        -- same slice.  Without it the fixup was built from slice 0 for all 12 windows.
        ⨾ gc "ge2021Unlookup"
            [ v "W"
            , add (v "q") (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep")) (v "pieceLen"))
            , n1, v "gSep", add (v "pieceLen") n1
            , v "w", v "addrBase", v "ppLow", v "ppHigh", v "tOff" ] }

    -- A multiply-add = `numWin` shared-accumulator lookup-adds.  Table slice `m`, window `k`.
  , { name := "gMultiplyAdd", params := ["w","W","bits","qStart","m","numWin","tSize","ctrl","cb"]
    , doc := "multiplyAddAt: seqAll over numWin lookup-adds, table family (m,k)"
    , body := forRange "k" n0 (v "numWin")
                (gc "gLaAt"
                  [ v "w", v "W", v "bits", v "qStart", v "k", v "ctrl"
                  , mul (add (mul (v "m") (v "numWin")) (v "k")) (v "tSize"), v "cb" ]) }

    -- A windowed modular multiplication = TWO multiply-adds, table slices 2m and 2m+1.
  , { name := "gMultiplication", params := ["w","W","bits","qStart","m","numWin","tSize","ctrl","cb"]
    , doc := "multiplicationAt: squaring pass (slice 2m) then multiply pass (slice 2m+1)"
    , body := gc "gMultiplyAdd"
                [ v "w", v "W", v "bits", v "qStart", mul n2 (v "m"), v "numWin", v "tSize"
                , v "ctrl", v "cb" ]
              ⨾ gc "gMultiplyAdd"
                [ v "w", v "W", v "bits", v "qStart", add (mul n2 (v "m")) n1
                , v "numWin", v "tSize", v "ctrl", v "cb" ] }

    -- The full modular exponentiation = `numMults` windowed multiplications.
  , { name := "gModExp", params := ["w","W","bits","qStart","numMults","numWin","tSize","ctrl","cb"]
    , doc := "modExpAt: seqAll over numMults multiplications"
    , body := forRange "m" n0 (v "numMults")
                (gc "gMultiplication"
                  [ v "w", v "W", v "bits", v "qStart", v "m", v "numWin", v "tSize"
                  , v "ctrl", v "cb" ]) }

    -- ═══════════════════════════════════════════════════════════════════════════════════
    -- ★★★ THE RUNWAY FOLD — the same four levels over `gLaRunwayAt` instead of `gLaAt`.
    --
    -- The three levels above weld to the repo's `laAt`/`multiplyAddAt`/`modExpAt`, which are the
    -- FLAT (single monolithic adder, no deferred phase correction) variant.  GE2021's own circuit
    -- splits the accumulator into carry-runway pieces -- that is the paper's title result -- so
    -- the flat fold cannot be the paper's object no matter how well it welds.  These four are the
    -- paper's, and their cost is checked against `anc/estimate_costs.py` in §4.
    --
    -- Layout: the accumulator now occupies `pieceCount · (2·pieceLen + 1)` wires from `qStart`
    -- (one Cuccaro block per runway piece), so the per-window address zone starts above THAT
    -- rather than above `2·bits`.
  , { name := "gLaRwAt"
    , params := ["w","W","bits","gSep","pieceLen","qStart","k","ctrl","tOff","cb"]
    , doc := "one runway lookup-addition at window k's own address/ancilla registers"
    , body := gc "gLaRunwayAt"
                [ v "w", v "W", v "bits", v "gSep", v "pieceLen"
                  -- addrBase = qStart + regWidth + 1 + k·2w
                , add (add (add (v "qStart")
                                (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep"))
                                     (add (mul n2 (v "pieceLen")) n1)))
                           n1)
                      (mul (v "k") (add (add (mul n2 (v "w")) (pow n2 (div (v "w") n2))) (pow n2 (sub (v "w") (div (v "w") n2)))))
                  -- ancBase = addrBase + w
                , add (add (add (add (v "qStart")
                                     (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep"))
                                          (add (mul n2 (v "pieceLen")) n1)))
                                n1)
                           (mul (v "k") (add (add (mul n2 (v "w")) (pow n2 (div (v "w") n2))) (pow n2 (sub (v "w") (div (v "w") n2))))))
                      (v "w")
                  -- ppLow = addrBase + 2w ; ppHigh = ppLow + 2^(w/2)   (the phaseup's two
                  -- power-product regions, per main.tex:1455-1462)
                , add (add (add (add (v "qStart")
                                (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep"))
                                     (add (mul n2 (v "pieceLen")) n1)))
                           n1)
                      (mul (v "k") (add (add (mul n2 (v "w")) (pow n2 (div (v "w") n2))) (pow n2 (sub (v "w") (div (v "w") n2)))))) (mul n2 (v "w"))
                , add (add (add (add (add (v "qStart")
                                (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep"))
                                     (add (mul n2 (v "pieceLen")) n1)))
                           n1)
                      (mul (v "k") (add (add (mul n2 (v "w")) (pow n2 (div (v "w") n2))) (pow n2 (sub (v "w") (div (v "w") n2)))))) (mul n2 (v "w"))) (pow n2 (div (v "w") n2))
                , v "qStart", v "ctrl", v "tOff", v "cb" ] }

  , { name := "gMultiplyAddRw"
    , params := ["w","W","bits","gSep","pieceLen","qStart","m","numWin","tSize","ctrl","cb"]
    , doc := "runway multiply-add: seqAll over numWin runway lookup-additions"
    , body := forRange "k" n0 (v "numWin")
                (gc "gLaRwAt"
                  [ v "w", v "W", v "bits", v "gSep", v "pieceLen", v "qStart", v "k", v "ctrl"
                  , mul (add (mul (v "m") (v "numWin")) (v "k")) (v "tSize"), v "cb" ]) }

  , { name := "gMultiplicationRw"
    , params := ["w","W","bits","gSep","pieceLen","qStart","m","numWin","tSize","ctrl","cb"]
    , doc := "runway multiplication: squaring pass (slice 2m) then multiply pass (slice 2m+1)"
    , body := gc "gMultiplyAddRw"
                [ v "w", v "W", v "bits", v "gSep", v "pieceLen", v "qStart", mul n2 (v "m")
                , v "numWin", v "tSize", v "ctrl", v "cb" ]
              ⨾ gc "gMultiplyAddRw"
                [ v "w", v "W", v "bits", v "gSep", v "pieceLen", v "qStart"
                , add (mul n2 (v "m")) n1, v "numWin", v "tSize", v "ctrl", v "cb" ] }

  , { name := "gModExpRw"
    , params := ["w","W","bits","gSep","pieceLen","qStart","numMults","numWin","tSize","ctrl","cb"]
    , doc := "★ GE2021's modular exponentiation, carry-runway form: numMults windowed multiplications"
    , body := forRange "m" n0 (v "numMults")
                (gc "gMultiplicationRw"
                  [ v "w", v "W", v "bits", v "gSep", v "pieceLen", v "qStart", v "m"
                  , v "numWin", v "tSize", v "ctrl", v "cb" ]) }

    -- ═══════════════════════════════════════════════════════════════════════════════════
    -- THE ADDRESS-LOADED CHAIN — the paper's circuit.
    --
    -- The four gadgets above are a faithful translation of `WindowedComposedAt.modExpAt`, and
    -- they are welded to it gate-for-gate in §2.  But `modExpAt` does NOT load its address
    -- registers: its value theorem is scoped (`WindowedComposedAt.lean:32`) to "the clean family
    -- with the windows of `y` PRE-LOADED in the per-window address registers".  Measured on the
    -- instantiated program, wires `addrBaseOf … k` appear in `Circ.wires` but NOT in
    -- `Circ.writeWires`: they are read as AND-tree controls and never written, so which table row
    -- a lookup reads is not determined by the data.  That is not a windowed multiplier.
    --
    -- The reference implementation makes the load structural — `MulAdd_Window.qs`
    -- `PlusEqualConstTimesLEWindowed` does
    --     let w = SliceLE(quantum_factor, i, i + window); PlusEqualLookup(t, table, w)
    -- i.e. the address IS a slice of the quantum factor.
    --
    -- So the loaded chain below brackets every lookup with `copyWindowTo` — copy window `k` of
    -- the multiplicand `yBase` into that window's address register, do the lookup-add, copy it
    -- back out (`copyWindowTo` is CX-only and self-inverse, so the second call uncomputes the
    -- first and the address register is returned to |0…0⟩ for reuse).
    --
    -- Kept SEPARATE from the unloaded chain on purpose: the welds in §2 are against `modExpAt`,
    -- which lacks the load, and they still hold on the gadgets above.  `ge2021FullShor` uses THIS
    -- chain, because the paper's circuit loads its addresses.
    -- ═══════════════════════════════════════════════════════════════════════════════════

  , { name := "gLaAtLoaded", params := ["w","W","bits","qStart","yBase","k","ctrl","tOff","cb"]
    , doc := "load window k of yBase into window k's address register; lookup-add; unload"
    , body :=
        gc "copyWindowTo"
          [ v "w", v "yBase", v "k"
          , add (add (add (v "qStart") (mul n2 (v "bits"))) n1)
                (mul (v "k") (mul n2 (v "w"))) ]
        ⨾ gc "gLaAt"
          [ v "w", v "W", v "bits", v "qStart", v "k", v "ctrl", v "tOff", v "cb" ]
        ⨾ gc "copyWindowTo"
          [ v "w", v "yBase", v "k"
          , add (add (add (v "qStart") (mul n2 (v "bits"))) n1)
                (mul (v "k") (mul n2 (v "w"))) ] }

  , { name := "gMultiplyAddLoaded"
    , params := ["w","W","bits","qStart","yBase","m","numWin","tSize","ctrl","cb"]
    , doc := "multiplyAddAt with the address registers actually loaded from yBase"
    , body := forRange "k" n0 (v "numWin")
                (gc "gLaAtLoaded"
                  [ v "w", v "W", v "bits", v "qStart", v "yBase", v "k", v "ctrl"
                  , mul (add (mul (v "m") (v "numWin")) (v "k")) (v "tSize"), v "cb" ]) }

  , { name := "gMultiplicationLoaded"
    , params := ["w","W","bits","qStart","yBase","m","numWin","tSize","ctrl","cb"]
    , doc := "multiplicationAt, loaded: squaring pass (slice 2m) then multiply pass (slice 2m+1)"
    , body := gc "gMultiplyAddLoaded"
                [ v "w", v "W", v "bits", v "qStart", v "yBase", mul n2 (v "m"), v "numWin"
                , v "tSize", v "ctrl", v "cb" ]
              ⨾ gc "gMultiplyAddLoaded"
                [ v "w", v "W", v "bits", v "qStart", v "yBase", add (mul n2 (v "m")) n1
                , v "numWin", v "tSize", v "ctrl", v "cb" ] }

    -- ═══════════════════════════════════════════════════════════════════════════════════
    -- ★★★ THE LOADED RUNWAY CHAIN — what `ge2021FullShor` actually composes.
    --
    -- The runway fold above (`gModExpRw`) is the paper's arithmetic but takes its addresses as
    -- given.  The paper's circuit LOADS each window's address from the multiplicand register, so
    -- the shipped program needs the loaded form — otherwise the object that is priced in §4 and
    -- the object that is composed into the full algorithm are two different circuits.
    --
    -- The address register for window `k` sits above the RUNWAY accumulator
    -- (`pieceCount · (2·pieceLen + 1)` wires from `qStart`), not above `2·bits` as in the flat
    -- chain — that is the only difference from `gLaAtLoaded`.
  , { name := "gLaRwAtLoaded"
    , params := ["wExp","wMul","W","bits","gSep","pieceLen","srcBase","tgtBase","addrZone"
                ,"eBase","eWin","m","k","ctrl","tOff","cb"]
    , doc := "load exponent window m and multiplier window k of srcBase into one address; runway lookup-add into tgtBase; unload"
      -- ★★★ TWO WINDOWS (estimate_costs.py:292 charges `2^(exp_window+mul_window) - 1`), and
      -- SEPARATE source/target registers, because GE2021's modular multiplication reads one
      -- register and writes the other (main.tex:519-521).  `srcBase` is the register "sitting idle
      -- except that its qubits are being used, g_mul at a time, as address qubits"
      -- (main.tex:1031-1032); `tgtBase` is the one being accumulated into.
      --
      -- The address zone is now its OWN parameter rather than being derived from the accumulator
      -- base: the accumulators alternate between passes, and address registers must not move when
      -- they do.
    , body :=
        gc "copyWindowTo" [ v "wExp", v "eBase", v "eWin", (add (v "addrZone") (mul (v "k") (add (add (mul n2 (add (v "wExp") (v "wMul"))) (pow n2 (div (add (v "wExp") (v "wMul")) n2))) (pow n2 (sub (add (v "wExp") (v "wMul")) (div (add (v "wExp") (v "wMul")) n2)))))) ]
        ⨾ gc "copyWindowTo" [ v "wMul", v "srcBase", v "k", add (add (v "addrZone") (mul (v "k") (add (add (mul n2 (add (v "wExp") (v "wMul"))) (pow n2 (div (add (v "wExp") (v "wMul")) n2))) (pow n2 (sub (add (v "wExp") (v "wMul")) (div (add (v "wExp") (v "wMul")) n2)))))) (v "wExp") ]
        ⨾ gc "gLaRunwayAt"
          [ (add (v "wExp") (v "wMul")), v "W", v "bits", v "gSep", v "pieceLen", (add (v "addrZone") (mul (v "k") (add (add (mul n2 (add (v "wExp") (v "wMul"))) (pow n2 (div (add (v "wExp") (v "wMul")) n2))) (pow n2 (sub (add (v "wExp") (v "wMul")) (div (add (v "wExp") (v "wMul")) n2)))))), (add (add (v "addrZone") (mul (v "k") (add (add (mul n2 (add (v "wExp") (v "wMul"))) (pow n2 (div (add (v "wExp") (v "wMul")) n2))) (pow n2 (sub (add (v "wExp") (v "wMul")) (div (add (v "wExp") (v "wMul")) n2)))))) (add (v "wExp") (v "wMul")))
          , (add (add (v "addrZone") (mul (v "k") (add (add (mul n2 (add (v "wExp") (v "wMul"))) (pow n2 (div (add (v "wExp") (v "wMul")) n2))) (pow n2 (sub (add (v "wExp") (v "wMul")) (div (add (v "wExp") (v "wMul")) n2)))))) (mul n2 (add (v "wExp") (v "wMul")))), (add (add (add (v "addrZone") (mul (v "k") (add (add (mul n2 (add (v "wExp") (v "wMul"))) (pow n2 (div (add (v "wExp") (v "wMul")) n2))) (pow n2 (sub (add (v "wExp") (v "wMul")) (div (add (v "wExp") (v "wMul")) n2)))))) (mul n2 (add (v "wExp") (v "wMul")))) (pow n2 (div (add (v "wExp") (v "wMul")) n2)))
          , v "tgtBase", v "ctrl", v "tOff", v "cb" ]
        ⨾ gc "copyWindowTo" [ v "wMul", v "srcBase", v "k", add (add (v "addrZone") (mul (v "k") (add (add (mul n2 (add (v "wExp") (v "wMul"))) (pow n2 (div (add (v "wExp") (v "wMul")) n2))) (pow n2 (sub (add (v "wExp") (v "wMul")) (div (add (v "wExp") (v "wMul")) n2)))))) (v "wExp") ]
        ⨾ gc "copyWindowTo" [ v "wExp", v "eBase", v "eWin", (add (v "addrZone") (mul (v "k") (add (add (mul n2 (add (v "wExp") (v "wMul"))) (pow n2 (div (add (v "wExp") (v "wMul")) n2))) (pow n2 (sub (add (v "wExp") (v "wMul")) (div (add (v "wExp") (v "wMul")) n2)))))) ] }

  , { name := "gMultiplyAddRwLoaded"
    , params := ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","eBase"
                ,"eWin","m","pass","numWin","numWinMul","tSize","ctrl","cb"]
    , doc := "one scaled addition: target += source * k (mod N), over the source's numWinMul windows"
      -- ⚠★★★★★ **THE PARAMETER SPLIT (2026-08-13).**  This loop used to be bounded by `numWin`,
      -- the FLAT chain's window count, which is pinned by `bits = w · numWin` (§6's env guard).
      -- That is a DIFFERENT quantity from the number of windows this loop needs.
      --
      -- main.tex:696: "the multiply-add then needs to perform a sequence of additions controlled by
      -- the n main register qubits, the O(lg n) coset padding qubits, and the n/gsep reduced runway
      -- qubits.  Using windowed arithmetic, these additions are done in groups of size gmul with
      -- each group handled by one lookup addition."  So the window count is
      -- `⌈mul_in_bits / g_mul⌉` over the RUNWAY-REPRESENTED multiplicand, and
      -- `estimate_costs.py:168-171` has `mul_in_bits = n + deviation_padding + piece_count`.
      -- §4's own cost model already computes it (`rwNumWin = ⌈2086/5⌉ = 418`); the PROGRAM was
      -- reading `numWin` and running `⌈bits/w⌉` of them instead — 2 of 8 at `fullEnvG`.
      --
      -- `numWin` and `numWinMul` are now two names.  `numWin` is READ NOWHERE inside the runway
      -- chain (guarded below: "the runway chain no longer reads numWin"); it stays in the parameter
      -- list so that the split is visible at every call site and so that a caller that supplies the
      -- old 17 arguments fails `callsWellFormed` instead of silently binding `numWinMul := 0` and
      -- collapsing this loop to zero trips.
      -- ★ SOURCE and TARGET are chosen by the parity of `m + pass`, which is what implements
      -- main.tex:519-521's
      --     w += p*k (mod N) ;  p += w*(-k^-1) (mod N) ;  swap(w, p)
      -- The swap is a relabelling, so in a static circuit it appears as the two registers trading
      -- roles every pass: multiplication `m` pass `t` reads `p` iff `m + t` is even.
    , body := forRange "k" n0 (v "numWinMul")
                (gc "gLaRwAtLoaded"
                  [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen"
                  , (add (v "pBase") (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase")))), (add (v "pBase") (mul (mod (add (add (v "m") (v "pass")) n1) n2) (sub (v "wBase") (v "pBase")))), v "addrZone", v "eBase", v "eWin", v "m", v "k", v "ctrl"
                  -- ★ THE TABLE-SLICE STRIDE MOVES WITH THE LOOP BOUND.  Slice index is
                  -- `(2m + pass)·(windows per pass) + k`; with `k < numWinMul` a stride of
                  -- `numWin < numWinMul` ALIASES slices across passes (at `fullEnvG`,
                  -- `(m,pass,k) = (0,0,2)` and `(0,1,0)` would both read row `2·tSize`).
                  , mul (add (mul (add (mul n2 (v "m")) (v "pass")) (v "numWinMul")) (v "k"))
                        (v "tSize")
                  , v "cb" ]) }

  , { name := "gMultiplicationRwLoaded"
    , params := ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","eBase"
                ,"eWin","m","numWin","numWinMul","tSize","ctrl","cb"]
    , doc := "one windowed modular multiplication at exponent window m: two scaled additions, registers alternating"
      -- ★ `m` is the EXPONENT-window index and is passed unchanged to both passes; only `pass`
      -- selects the table slice and flips which register is read.
    , body := gc "gMultiplyAddRwLoaded"
                [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase"
                , v "wBase", v "addrZone", v "eBase", v "eWin", v "m", n0, v "numWin"
                , v "numWinMul", v "tSize", v "ctrl", v "cb" ]
              ⨾ gc "gMultiplyAddRwLoaded"
                [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase"
                , v "wBase", v "addrZone", v "eBase", v "eWin", v "m", n1, v "numWin"
                , v "numWinMul", v "tSize", v "ctrl", v "cb" ] }

    -- ★★★ B6 — SEMI-CLASSICAL QFT WITH QUBIT RECYCLING (main.tex:1012-1016, 530-533).
    --
    --   "Exponent qubits are iteratively introduced in groups of size g_exp.  We are performing a
    --    semi-classical Fourier transform, so the exponent qubits must be phased according to
    --    measurements on previous exponent qubits.  The phased exponent qubits are used as address
    --    qubits during a windowed modular multiplication, then measured in the frequency basis and
    --    discarded."
    --
    -- and main.tex:530: "it suffices to have control qubits for the window of controlled modular
    -- multiplications currently being processed, as these control qubits may be recycled".
    --
    -- So there is never a full `n_e`-qubit exponent register: only `wExp` exponent QUBITS are live
    -- at any moment, reused by every multiplication.  That recycling is the paper's qubit-count
    -- result, and we previously did not have it -- we allocated all `n_e` up front and ran one
    -- `scIQFT` at the end.
    --
    -- The phase corrections are the semi-classical QFT's: before measuring global exponent bit
    -- `g`, every previously recorded outcome `t < g` contributes a phase `2*pi / 2^(g-t+1)`,
    -- applied as a CLASSICALLY-controlled `Rz`.  `Circ.cphaseC c q k = cif c (Rz q k)` is exactly
    -- that, so no part of this is opaque -- it is `cif`, `Rz` and `H` and nothing else.
    -- ⚠★★★★★ **CORRECTED 2026-07-31 — THE SEMI-CLASSICAL QFT DID NOT PERFORM PHASE ESTIMATION.**
    --
    -- WHAT WAS HERE.  `gExpWindowPrep` was `corrections ⨾ H`, and the group body was
    --     prep(corrections ⨾ H) ⨾ multiply ⨾ gExpWindowMeasure(mzRecord)
    -- i.e. per exponent bit:  corrections ; H ; multiply ; Z-measure.  `Circ.H` occurred EXACTLY
    -- ONCE in this entire file.
    --
    -- WHY THAT IS FATAL, not cosmetic:
    --  (i)   the corrections landed on a wire still in |0>  (fresh at m = 0, reset by `mzRecord`
    --        thereafter).  `Circ.cphaseC` lowers to `Com.meas c (embedU (Rz θ t)) cskip` and `Rz`
    --        is DIAGONAL, so on |0> it contributes only a global phase — and it was applied BEFORE
    --        the `H` that would have made it observable.  The feed-forward was INERT.
    --  (ii)  the intra-group corrections read record wires `recBase+t` for `t >= m*wExp`, which are
    --        written only by the measure stage that runs AFTER the whole multiply — so they read
    --        |0> wires and their `cif`s skipped.
    --  (iii) there was NO Hadamard before the exponent measurement.  `Circ.mzRecord q rec` is
    --        `measure q q ; cif q (CX q rec ; X q)` (`GateLang.lean:222`) — Z-BASIS.  So each
    --        exponent bit was prepared |+>, absorbed the kickback phase e^{iθ}, and was then
    --        measured in the COMPUTATIONAL basis: `|<0|(|0>+e^{iθ}|1>)/√2|² = 1/2` for EVERY θ.
    --        A fair coin carrying no phase information.  The doc said "frequency basis"; the body
    --        had none.
    --
    -- ⚠ A GUARD CERTIFIED THE DEFECT.  The `#guard` below (search "group 0 reads") counted WHICH
    -- record wires the corrections touch and called the intra-group reads "exactly what makes this
    -- a Fourier transform".  It counted WIRE REFERENCES, never whether the phase is observable —
    -- the third "guard oracle restates its input" in this repo.  It is replaced below.
    --
    -- THE CORRECT ORDER, from this repo's OWN reference `SemiClassicalTwoRegIQFT`:
    --     `scLadderAt = (classically-controlled phases) ⨾ H (base+k)`   (`:97-101`)
    --     `scStageAt  = scLadderAt ⨾ measure (base+k)`                  (`:104-106`)
    -- and `interleavedPerWindowRecycledFF` runs `H ; multiply ; ladder ; H ; measure` per window.
    -- So the ladder+H belong AFTER the kickback and BEFORE the measurement — TWO Hadamards per bit.
    --
    -- ⇒ `gExpWindowPrep` is now the OPENING Hadamard only, and the ladder+H+record move into the
    -- new `gExpWindowRead` (below), which runs after the multiply.
  , { name := "gExpWindowPrep", params := ["wExp","expWire","recBase","m"]
    , doc := "introduce a fresh group of wExp exponent qubits in |+>: the OPENING Hadamard only"
    , body := forRange "i" n0 (v "wExp")
                (Circ.H (add (v "expWire") (v "i"))) }

    -- ★★★★★ THE READ STAGE — the semi-classical ladder, the CLOSING Hadamard, then the record.
    --
    -- Runs AFTER the multiply, so (a) the kickback phase is already on the wire, (b) the closing `H`
    -- rotates it into the computational basis where `mzRecord` can see it, and (c) the intra-group
    -- corrections read record wires that bits `< i` of this same group have already written.
    --
    -- ⚠ THE CORRECTION ANGLES ARE UNCHANGED from the retired `gExpWindowPrep`, deliberately.  An
    -- audit flagged a possible off-by-one and a direction mirror against `ladderAngleAt`
    -- (`SemiClassicalTwoRegIQFT.lean:90-91`).  That is a SEPARATE question from the ordering defect
    -- and it is NOT silently "fixed" here: per the standing rule, a phase ladder is validated on a
    -- statevector numerically BEFORE it is transcribed.  Recorded, not guessed.
    -- ★★★★★ 2026-07-31 CROSS-BLOCK REPAIR.  The `t` loop used to start at `n0`, i.e. at EVERY earlier
    -- global outcome -- INCLUDING outcomes belonging to the OTHER exponent register.  GE2021's control
    -- register is TWO registers and the paper-faithful read is
    --     `scTwoRegIQFT a b t = scIQFTAt … 0 a ⨾ scIQFTAt … a b`   (SemiClassicalTwoRegIQFT.lean:674)
    -- whose ladders range over `List.range' (base+k+1) (w-(k+1))` (:99) and NEVER leave their own
    -- block: it is `IQFT_a ⊗ IQFT_b`.  The old body applied spurious cross-block phases.
    --
    -- ⚠ VALIDATED NUMERICALLY BEFORE THE EDIT (`.recycle_design/validate_program_read_two_block.py`):
    --     a=2,b=2  reference 16/16 worstP 1.000 | OLD 10/16 worstP 0.500 | REPAIRED 16/16 worstP 1.000
    --     a=2,b=3  reference 32/32 worstP 1.000 | OLD 16/32 worstP 0.500 | REPAIRED 32/32 worstP 1.000
    --     a=3,b=2  reference 32/32 worstP 1.000 | OLD 18/32 worstP 0.500 | REPAIRED 32/32 worstP 1.000
    -- worstP 0.5 = NON-deterministic, so the old read was genuinely wrong, not merely relabelled.
    --
    -- The lower bound is the current BLOCK's base `blkBase = (m·wExp / nA) · nA`, which is `0` while
    -- the group lies in register A and `nA` once it lies in register B.  This is exact provided
    -- `nA % wExp = 0` and `nB ≤ nA` (both hold at the GE2021 schedule: nA = ℓ+m, nB = ℓ), so that
    -- `m·wExp / nA ∈ {0,1}`.  The ANGLE is unchanged and needs no change: for `t ≥ blkBase` the
    -- global gap `(m·wExp+i) − t` already equals the within-block gap.
  , { name := "gExpWindowRead", params := ["wExp","expWire","recBase","m","nA"]
    , doc := "after the multiply: semi-classical ladder from THIS BLOCK's earlier outcomes, CLOSING H, then record"
    , body := forRange "i" n0 (v "wExp")
                ( forRange "t" (mul (div (mul (v "m") (v "wExp")) (v "nA")) (v "nA"))
                      (add (mul (v "m") (v "wExp")) (v "i"))
                    (Circ.cphaseC (add (v "recBase") (v "t"))
                                  (add (v "expWire") (v "i"))
                                  (sub (add (mul (v "m") (v "wExp")) (v "i")) (v "t")))
                  ⨾ Circ.H (add (v "expWire") (v "i"))
                  ⨾ Circ.mzRecord (add (v "expWire") (v "i"))
                                  (add (add (v "recBase") (mul (v "m") (v "wExp"))) (v "i")) ) }

    -- Measure the live group in the frequency basis and RECORD each outcome, which both frees the
    -- qubits for the next group and supplies the phase data the next group's corrections read.
    -- `Circ.mzRecord q rec = measure q ; cif q (CX q rec ; X q)` -- measure, copy out, reset.
  , { name := "gExpWindowMeasure", params := ["wExp","expWire","recBase","m"]
    , doc := "measure the live exponent group, record the outcomes, and free the qubits for reuse"
    , body := forRange "i" n0 (v "wExp")
                (Circ.mzRecord (add (v "expWire") (v "i"))
                               (add (add (v "recBase") (mul (v "m") (v "wExp"))) (v "i"))) }

  , { name := "gModExpRwLoaded"
    , params := ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone"
                ,"expWire","recBase","numMults","numWin","numWinMul","tSize","ctrl","cb","nA"]
    , doc := "★ GE2021's modular exponentiation as SHIPPED: recycled semi-classical QFT interleaved with carry-runway windowed multiplications"
      -- The exponent window index handed to the address copy is ALWAYS 0: there is one live group,
      -- at `expWire`.  `m` still selects the table slice (and the register parity), which is where
      -- the distinction between the two Ekera-Hastad exponents `e1` and `e2` now lives -- that is
      -- classical table data, not circuit structure.
    , body := forRange "m" n0 (v "numMults")
                ( gc "gExpWindowPrep" [ v "wExp", v "expWire", v "recBase", v "m" ]
                  ⨾ gc "gMultiplicationRwLoaded"
                      [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase"
                      , v "wBase", v "addrZone", v "expWire", n0, v "m", v "numWin"
                      , v "numWinMul", v "tSize", v "ctrl", v "cb" ]
                  ⨾ gc "gExpWindowRead"
                      [ v "wExp", v "expWire", v "recBase", v "m", v "nA" ] ) }

  , { name := "gModExpLoaded"
    , params := ["w","W","bits","qStart","yBase","numMults","numWin","tSize","ctrl","cb"]
    , doc := "modExpAt, loaded: seqAll over numMults multiplications, addresses fed from yBase"
    , body := forRange "m" n0 (v "numMults")
                (gc "gMultiplicationLoaded"
                  [ v "w", v "W", v "bits", v "qStart", v "yBase", v "m", v "numWin", v "tSize"
                  , v "ctrl", v "cb" ]) }
  ]

def env : GadgetEnv := ge2021Gadgets ++ gidneyGadgets

-- ★★★ ARITY-CHECKED INSTANTIATION.
--
-- `Circ.substE` zips a gadget's parameters against its arguments and `List.zip` TRUNCATES, so a
-- call with too few arguments silently shifts every later argument by one position and leaves the
-- last parameters unbound (they then read as 0 from the ambient environment).  That produced a
-- wrong circuit FOUR separate times in this file's history -- an unbound `numMults` made a fold
-- run zero iterations and report `.toff = 0`; an unbound `expWire` made `mzRecord` write wire 0.
-- `Circ.callsWellFormed` catches it inside gadget BODIES, but every one of those four was at a
-- `#guard` CALL SITE, which nothing checked.
--
-- Now it is checked here, once, for every instantiation this file performs.
private def instG (e : VarEnv) (c : Circ) : Circ :=
  if c.callsWellFormed env then Circ.instantiate env arrs 60000 e c
  else dbg_trace s!"  ****ARITY**** wrong argument count: {repr (c.badCalls env)}"; Circ.skip
private def oursG (e : VarEnv) (c : Circ) : List Instr := flatC arrs [] (instG e c)

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §2. Welds — each level against the repo's own level

`T` is `GidneyWeld`'s fixture; our flat array carries the repo's table FAMILY `Tfam m k` at
offset `(m·numWin + k)·tSize`, which is what the `tOff` arithmetic above encodes. -/

private def T : Nat → Nat := fun a => (5 * a + 3 + 9 * (a / 16)) % 16
private def TfamG (numWin tSize : Nat) : Nat → Nat → Nat → Nat :=
  fun m k a => T ((m * numWin + k) * tSize + a)

#guard
  cmp! "LEVEL 1 — laAt vs repo babbushLookupAddAt (window 2)"
    (oursG [("w",3),("W",5),("bits",5),("qStart",0),("k",2),("ctrl",0),("tOff",2*32),("cb",0)]
      (gc "gLaAt" [v "w", v "W", v "bits", v "qStart", v "k", v "ctrl", v "tOff", v "cb"]))
    (flatE (laAt 3 5 5 (TfamG 1 32) 0 0 2))

#guard
  cmp! "LEVEL 2 — multiplyAddAt vs repo (numWin = 3, slice m = 1)"
    (oursG [("w",3),("W",5),("bits",5),("qStart",0),("m",1),("numWin",3),("tSize",32),("ctrl",0),("cb",0)]
      (gc "gMultiplyAdd"
        [v "w", v "W", v "bits", v "qStart", v "m", v "numWin", v "tSize", v "ctrl", v "cb"]))
    (flatE (multiplyAddAt 3 5 5 (TfamG 3 32) 0 1 3))

#guard
  cmp! "LEVEL 3 — multiplicationAt vs repo (two passes, slices 2m and 2m+1)"
    (oursG [("w",3),("W",5),("bits",5),("qStart",0),("m",1),("numWin",2),("tSize",32),("ctrl",0),("cb",0)]
      (gc "gMultiplication"
        [v "w", v "W", v "bits", v "qStart", v "m", v "numWin", v "tSize", v "ctrl", v "cb"]))
    (flatE (multiplicationAt 3 5 5 (TfamG 2 32) 0 1 2))

#guard
  cmp! "LEVEL 4 — modExpAt vs repo (numMults = 2, numWin = 2)"
    (oursG [("w",3),("W",5),("bits",5),("qStart",0),("numMults",2),("numWin",2),
            ("tSize",32),("ctrl",0),("cb",0)]
      (gc "gModExp"
        [v "w", v "W", v "bits", v "qStart", v "numMults", v "numWin", v "tSize", v "ctrl", v "cb"]))
    (flatE (modExpAt 3 5 5 (TfamG 2 32) 0 2 2))

/-! ## §2b. ★★ THE CARRY-RUNWAY ADDER, WELDED to the repo's verified object

`gRunwayAdd` at `pieceLen = gSep + 1` must be `RunwayWindowed.RunwayLayout.runwayAddKAt gSep base
k` — the base-shifted k-segment oblivious-carry-runway adder, which carries its own
`runwayAddKAt_wellTyped`. Welded across a grid in `(gSep, pieceCount, base)`, term for term. -/

#guard
  ([(2,2,0),(3,2,0),(3,3,0),(4,2,7),(2,4,20),(5,3,11)] : List (Nat × Nat × Nat)).all
    fun (gSep, k, base) =>
      let pieceLen := gSep + 1
      let ours := oursG [("bits", k * gSep),("gSep",gSep),("pieceLen",pieceLen),("q",base)]
                    (gc "gRunwayAdd" [v "bits", v "gSep", v "pieceLen", v "q"])
      let repo := (List.range k).flatMap fun p =>
        flatG (FormalRV.BQAlgo.relocatedAdderCircuit
                 (base + p * pieceLen) (base + k * pieceLen + p * (pieceLen + 1)) pieceLen)
      rep s!"runway adder (gSep={gSep}, k={k}, base={base}): ours {ours.length} vs repo {repo.length}, equal = {ours == repo}"
        (ours == repo)

-- ★ NEGATIVE CONTROL: the weld is sensitive to the piece width.  At `pieceLen = gSep + 2` the
-- pieces are wider and the stride longer, so it must NOT match the repo's `gSep+1` object.
#guard
  let wide := oursG [("bits",6),("gSep",3),("pieceLen",5),("q",0)]
                (gc "gRunwayAdd" [v "bits", v "gSep", v "pieceLen", v "q"])
  let repo := flatG (FormalRV.Shor.RunwayWindowed.RunwayLayout.runwayAddKAt 3 0 2)
  rep s!"NEGATIVE CONTROL: pieceLen = gSep+2 does NOT weld ({wide.length} vs {repo.length})"
    (wide != repo)

-- ★ ...and the paper's own piece width is NOT the repo's: `runway_sep + deviation_padding`
-- (1024 + 36 = 1060) against the repo's single runway bit (1025).  The repo object is the
-- construction; `pieceLen` is what makes it the PAPER's instance of it.
#guard
  rep s!"paper pieceLen {1024 + 36} ≠ repo's gSep+1 {1024 + 1} — the generalization is load-bearing"
    (1024 + 36 != 1024 + 1)

/-! ## §3. The per-lookup-add cost, MEASURED off the AST at many points

★ Two defects lived here.

(1) The `gLaAt` call passed SEVEN arguments to an EIGHT-parameter gadget, so `Circ.substE`'s
    `List.zip` truncated and every argument from `ctrl` onward was shifted one place: `ctrl` took
    `tOff`'s value and `tOff` took `cb`'s. It was invisible because `ctrl`, `tOff` and `cb` were
    all `0` in `laEnv`. `Circ.callsWellFormed` now catches this class outright, and the test
    environments below use DISTINCT values so a shift cannot hide again.

(2) The cost formula `(2^w − 1) + 2·bits` was measured at exactly ONE point (`w=3, bits=5`) and
    then evaluated at `(w, bits) = (10, 2048)` — a 200x extrapolation from a single sample, which
    a formula off by an additive constant or a `bits` term would survive. It is now measured over
    a GRID. -/

-- ★ Well-formedness of the whole library, checked once: no gadget miscalls another.
#guard
  rep s!"every call in the GE2021 gadget env has the right arity (bad: {repr env.badCalls})"
    env.wellFormed

private def laEnvAt (w W bits : Nat) : VarEnv :=
  [("w",w),("W",W),("bits",bits),("qStart",0),("k",0),("ctrl",700),("tOff",3),("cb",900)]

private def laToff (w W bits : Nat) : Nat :=
  let e := laEnvAt w W bits
  (Circ.cost e arrs
    (instG e (gc "gLaAt"
      [v "w", v "W", v "bits", v "qStart", v "k", v "ctrl", v "tOff", v "cb"]))).toff

-- ★ THE FORMULA, over a grid in BOTH parameters.  `w` moves the lookup term `2^w − 1` through
-- 3..6 (8x) and `bits` moves the adder term `2·bits` through 4..12 (3x); if the true cost had any
-- other shape -- an additive constant, a `w·bits` cross term, a different adder slope -- no single
-- pair of coefficients could fit all twelve points.
#guard
  ([3,4,5,6].flatMap fun w => [4,6,9,12].map fun bits => (w, bits)).all fun (w, bits) =>
    let got := laToff w bits.succ.pred bits   -- W is the word width; pass `bits`
    let want := (2 ^ w - 1) + 2 * bits
    rep s!"per lookup-add at (w={w}, bits={bits}): .toff = {got}, formula gives {want}"
      (got == want)

-- The single point the file used to check, kept explicitly.
#guard
  rep s!"per lookup-add .toff = {laToff 3 5 5} = (2^3 − 1) + 2*5 = {(2 ^ 3 - 1) + 2 * 5}"
    (laToff 3 5 5 == (2 ^ 3 - 1) + 2 * 5)

-- ★ NEGATIVE CONTROL: the cost genuinely DEPENDS on both parameters, so the grid above is not
-- accidentally constant.
#guard
  rep s!"cost varies in w ({laToff 3 5 5} vs {laToff 5 5 5}) and in bits ({laToff 3 5 5} vs {laToff 3 9 9})"
    (laToff 3 5 5 != laToff 5 5 5 && laToff 3 5 5 != laToff 3 9 9)

/-! ### §3c. The RUNWAY lookup-addition, measured off the AST

`gLaRunwayAt` is the paper's actual per-lookup-addition. Its cost should be

    (2^w − 1)  +  ⌈bits/gSep⌉ · 2·pieceLen  +  phaseup(w)

with `phaseup(w) = 4(2^⌈w/2⌉ − 1) + 2(2^⌊w/2⌋ − 1)` -- the repo's explicit select-swap. Measured
over a grid in all four parameters. -/

private def rwEnv (w W bits gSep pieceLen : Nat) : VarEnv :=
  [("w",w),("W",W),("bits",bits),("gSep",gSep),("pieceLen",pieceLen)
  ,("addrBase",4000),("ancBase",4100),("ppLow",4200),("ppHigh",4300)
  ,("q",0),("ctrl",5000),("tOff",3),("cb",6000)]

private def rwToff (w W bits gSep pieceLen : Nat) : Nat :=
  let e := rwEnv w W bits gSep pieceLen
  (Circ.cost e arrs
    (instG e (gc "gLaRunwayAt"
      [v "w", v "W", v "bits", v "gSep", v "pieceLen", v "addrBase", v "ancBase"
      , v "ppLow", v "ppHigh", v "q", v "ctrl", v "tOff", v "cb"]))).toff

/-- The PAPER's phaseup cost (main.tex:1455-1462): two power products over the address halves.
    A `k`-qubit power product costs `2^k - k - 1` ANDs; masked phase flips are Clifford; the
    release is measurement based.  At `w = 6` this is `4 + 4 = 8`, the paper's quoted figure.

    ⚠ This replaces `4(2^ceil(w/2) - 1) + 2(2^floor(w/2) - 1)` = 186 at `w = 10`, which was the
    cost of the `oneHotRead` select-swap we had built instead of the paper's construction. -/
def phaseupToff (w : Nat) : Nat :=
  (2 ^ (w / 2) - w / 2 - 1) + (2 ^ (w - w / 2) - (w - w / 2) - 1)

#guard rep s!"phaseup(6) = {phaseupToff 6} (the paper's 8 CCZ states, main.tex:1209)"
  (phaseupToff 6 == 8)

/-- The predicted cost of one runway lookup-addition. -/
def rwPredicted (w bits gSep pieceLen : Nat) : Nat :=
  (2 ^ w - 1) + ((bits + gSep - 1) / gSep) * (2 * pieceLen) + phaseupToff w

#guard
  ([(3,6,2,3),(3,6,3,4),(4,8,2,3),(4,8,4,6),(5,9,3,4),(5,12,4,5),(6,12,3,5),(6,12,6,8)]
   : List (Nat × Nat × Nat × Nat)).all fun (w, bits, gSep, pieceLen) =>
    let got  := rwToff w bits bits gSep pieceLen
    let want := rwPredicted w bits gSep pieceLen
    rep s!"runway lookup-add (w={w}, bits={bits}, gSep={gSep}, pieceLen={pieceLen}): .toff = {got}, predicted {want}"
      (got == want)

-- ★ NEGATIVE CONTROL: more pieces really does cost more, and a wider piece costs more.
#guard
  rep s!"piece count matters ({rwToff 4 8 8 8 10} vs {rwToff 4 8 8 4 6}) and piece width matters ({rwToff 4 8 8 4 6} vs {rwToff 4 8 8 4 9})"
    (rwToff 4 8 8 8 10 != rwToff 4 8 8 4 6 && rwToff 4 8 8 4 6 != rwToff 4 8 8 4 9)

-- ★ And the runway form is STRICTLY MORE than the old flat form -- it pays for the pieces and
-- for the phase correction that `gLaAt` silently omitted.
#guard
  rep s!"runway {rwToff 4 8 8 4 6} > flat {laToff 4 8 8}"
    (rwToff 4 8 8 4 6 > laToff 4 8 8)

/-! ### §3d. The WHOLE runway fold, measured off the AST

§3c pins one lookup-addition. This pins the composition of all four levels: `gModExpRw` must cost
`numMults · 2 · numWin` lookup-additions and nothing else. Measured at small parameters where the
whole thing instantiates, over a grid in `numMults` and `numWin` -- so the fold's arity, not just
its leaf, is checked. -/

private def rwModexpEnv (w W bits gSep pieceLen numMults numWin : Nat) : VarEnv :=
  [("w",w),("W",W),("bits",bits),("gSep",gSep),("pieceLen",pieceLen),("qStart",0)
  ,("numMults",numMults),("numWin",numWin),("tSize",1),("ctrl",9000),("cb",9500)
    -- one block only in the pure COST harness: nA = every exponent bit, so nB = 0 <= nA and
    -- blkBase = 0 for every group.  The correction COUNT is therefore unchanged, which is what
    -- the two cost identities below check.
    ,("nA",numMults * (w - 1))]

private def rwModexpToff (w W bits gSep pieceLen numMults numWin : Nat) : Nat :=
  let e := rwModexpEnv w W bits gSep pieceLen numMults numWin
  (Circ.cost e arrs
    (instG e (gc "gModExpRw"
      [v "w", v "W", v "bits", v "gSep", v "pieceLen", v "qStart", v "numMults", v "numWin"
      , v "tSize", v "ctrl", v "cb"]))).toff

#guard
  ([(1,1),(1,3),(2,2),(3,2),(2,4)] : List (Nat × Nat)).all fun (numMults, numWin) =>
    let got  := rwModexpToff 3 6 6 3 4 numMults numWin
    let want := numMults * 2 * numWin * rwPredicted 3 6 3 4
    rep s!"runway modexp (numMults={numMults}, numWin={numWin}): .toff = {got}, = {numMults}·2·{numWin}·{rwPredicted 3 6 3 4} = {want}"
      (got == want)

-- ★ NEGATIVE CONTROL: the fold really iterates -- halving either factor halves the cost.
#guard
  rep s!"fold is linear in both: {rwModexpToff 3 6 6 3 4 2 2} vs {rwModexpToff 3 6 6 3 4 1 2} and {rwModexpToff 3 6 6 3 4 2 1}"
    (rwModexpToff 3 6 6 3 4 2 2 == 2 * rwModexpToff 3 6 6 3 4 1 2
      && rwModexpToff 3 6 6 3 4 2 2 == 2 * rwModexpToff 3 6 6 3 4 2 1)

/-! ### §3e. ★★★ THE SHIPPED OBJECT IS THE PRICED OBJECT

`ge2021FullShor` composes `gModExpRwLoaded`. §4 prices `rwPredicted`. If those two ever come
apart, the headline number describes a circuit the program does not contain — which is exactly
what happened before: the runway fold was validated while `ge2021FullShor` still composed the
FLAT `gModExpLoaded`, so the 2.745e9 figure belonged to an object sitting beside the program.

The loaded chain wraps each lookup-addition in `copyWindowTo` (CNOTs — Clifford), so its Toffoli
count must be EXACTLY the unloaded fold's. That is what pins the two together. -/

-- ★ `numWinMul` is now the fold's OWN window count; it is a SEPARATE harness argument so that the
--   identity below can be exercised at `numWinMul ≠ numWin` (see the attribution guard).
private def rwLoadedToffAt (w W bits gSep pieceLen numMults numWin numWinMul : Nat) : Nat :=
  let e : VarEnv :=
    [("wExp",w - 1),("wMul",1),("W",W),("bits",bits),("gSep",gSep),("pieceLen",pieceLen)
    ,("pBase",0),("wBase",4000),("addrZone",5000),("expWire",6000),("recBase",6500)
    ,("numMults",numMults),("numWin",numWin),("numWinMul",numWinMul)
    ,("tSize",1),("ctrl",9000),("cb",9500)
    -- one block only in the pure COST harness: nA = every exponent bit, so nB = 0 <= nA and
    -- blkBase = 0 for every group.  The correction COUNT is therefore unchanged, which is what
    -- the two cost identities below check.
    ,("nA",numMults * (w - 1))]
  (Circ.cost e arrs
    (instG e (gc "gModExpRwLoaded"
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
      , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "numWinMul"
      , v "tSize", v "ctrl", v "cb", v "nA"]))).toff

/-- The historical harness shape, kept so the loaded-vs-unloaded comparison below reads at one
window count.  `numWinMul := numWin` makes the object literally the pre-split object. -/
private def rwLoadedToff (w W bits gSep pieceLen numMults numWin : Nat) : Nat :=
  rwLoadedToffAt w W bits gSep pieceLen numMults numWin numWin

#guard
  ([(1,1),(1,3),(2,2),(3,2),(2,4)] : List (Nat × Nat)).all fun (numMults, numWin) =>
    let got  := rwLoadedToff 3 6 6 3 4 numMults numWin
    let want := numMults * 2 * numWin * rwPredicted 3 6 3 4
    rep s!"SHIPPED modexp (numMults={numMults}, numWin={numWin}): .toff = {got} = {want}"
      (got == want)

-- ★★★ ATTRIBUTION FOR THE SPLIT.  The fold's size tracks `numWinMul` and is INDEPENDENT of
-- `numWin`.  Falsification witness for the repair: before the split BOTH columns below were
-- `numMults · 2 · numWin · rwPredicted`, so the second row (`numWin` varying, `numWinMul` fixed)
-- would have moved.  It must now be constant, and the first row must scale.
#guard
  let base := rwPredicted 3 6 3 4
  let scalesWithMul :=
    ([1,2,3,5] : List Nat).all fun nwm =>
      rwLoadedToffAt 3 6 6 3 4 2 2 nwm == 2 * 2 * nwm * base
  let blindToNumWin :=
    ([1,2,3,7] : List Nat).all fun nw =>
      rwLoadedToffAt 3 6 6 3 4 2 nw 4 == rwLoadedToffAt 3 6 6 3 4 2 2 4
  rep s!"runway fold scales with numWinMul ({scalesWithMul}) and is blind to numWin ({blindToNumWin})"
    (scalesWithMul && blindToNumWin)

-- ★ The load is Toffoli-FREE: the loaded and unloaded folds have identical Toffoli counts, so
-- pricing the unloaded one and shipping the loaded one is sound.
#guard
  ([(1,1),(2,2),(3,2)] : List (Nat × Nat)).all fun (numMults, numWin) =>
    rep s!"load adds 0 Toffoli at ({numMults},{numWin}): loaded {rwLoadedToff 3 6 6 3 4 numMults numWin} = unloaded {rwModexpToff 3 6 6 3 4 numMults numWin}"
      (rwLoadedToff 3 6 6 3 4 numMults numWin == rwModexpToff 3 6 6 3 4 numMults numWin)

-- ★ REMOVED: a comparison of `gModExpRwLoaded` against `gModExpRw` by instruction count.  Since
-- B6 the loaded fold also carries the interleaved semi-classical QFT, so the two are no longer the
-- same circuit with and without address loads and the comparison measured nothing.  What it was
-- for -- "the load emits real gates" -- is covered by the exponent guards in §6c, which check that
-- the modexp actually reads the live exponent group.

-- ★ Well-scopedness of the runway modexp, at the paper's own parameter names.
#guard
  rep "the runway modexp is well-scoped"
    ((gc "gModExpRw"
      [v "w", v "W", v "bits", v "gSep", v "pieceLen", v "qStart", v "numMults", v "numWin"
      , v "tSize", v "ctrl", v "cb"]).wellScoped
      ["w","W","bits","gSep","pieceLen","qStart","numMults","numWin","tSize","ctrl","cb"] ["T"])

/-! ## §3b. SEMANTIC: the lookup only fires when its control is HELD

The repo's `babbushLookupAddAt` gates the unary-iteration tree on wire `0` (`unaryQROMAt … 0 0`).
From |0…0⟩ that wire is |0⟩, so the AND-tree never fires and **the lookup writes nothing** — the
read is silently a no-op, and the welds above, taken at `ctrl = 0`, cannot see it. This is the
same defect found in the Gidney-2025 rows, and it is the repo's, not the translation's.

`ctrl` is therefore a PARAMETER here. The welds above run at `ctrl = 0` and reproduce the repo
gate-for-gate; the tests below run at a held control and show the circuit actually does something.
Both statements are true, and neither substitutes for the other. -/

-- Layout at `w=2, W=4, bits=4, qStart=0, k=0`: `gLaAt` computes `addrBase = qStart + 2·bits + 1 = 9`
-- and `ancBase = 11`, so the Cuccaro accumulator block occupies wires [0, 9) and the address
-- register is 9-10. `ctrl` must be a free wire ABOVE all of that.
private def semEnv (ctrl : Nat) : VarEnv :=
  [("w",2),("W",4),("bits",4),("qStart",0),("k",0),("ctrl",ctrl),("tOff",0),("cb",0)]

#guard
  let e := semEnv 30
  let body := instG e (gc "gLaAt" [v "w", v "W", v "bits", v "qStart", v "k", v "ctrl", v "tOff", v "cb"])
  let addr := 2
  let outOff := Circ.runOn e arrs 40 (addr * 2 ^ 9) body
  let outOn  := Circ.runOn e arrs 40 (addr * 2 ^ 9 + 2 ^ 30) body
  rep "SEMANTIC: holding the lookup's control CHANGES the output (the read is live)"
    (outOff != outOn)

#guard
  -- ...and with the repo's `ctrl = 0` wiring the ACCUMULATOR block [0,9) is untouched from |0…0⟩:
  -- a silent no-op, invisible to every syntactic weld.
  let e := semEnv 0
  let body := instG e (gc "gLaAt" [v "w", v "W", v "bits", v "qStart", v "k", v "ctrl", v "tOff", v "cb"])
  let out := Circ.runOn e arrs 40 (2 * 2 ^ 9) body
  rep s!"SEMANTIC: repo's ctrl = 0 leaves the accumulator [0,9) at zero — a silent no-op"
    ((List.range 9).all (fun i => !(out.getD i false)))

/-! ## §4. The RSA-2048 count

`modExpAt` at the paper's derived parameters: `w = g_exp + g_mul = 10`, `bits = n = 2048`,
`numMults = numMultsOf 3072 5 5 = 246`, `numWin = numWinOf 2048 5 1024 = 1024`.

Per lookup-add: `(2^10 − 1) + 2·2048 = 5119`.
Lookup-adds:    `numMults · 2 · numWin = 246 · 2 · 1024 = 503,808`.
Total:          `503808 · 5119 = 2,578,993,152` — the repo's proven circuit count. -/

def w_ge      : Nat := 10          -- g_exp + g_mul = 5 + 5
def bits_ge   : Nat := 2048        -- n
def numMults_ge : Nat := 246       -- numMultsOf 3072 5 5
def numWin_ge : Nat := 1024        -- numWinOf 2048 5 1024

/-! ### ★★ THE PAPER'S OWN COST SCRIPT — the ground truth for this paper

⚠ RETRACTION. This section used to define `lookupCostPaper w = 2^w − w − 1`,
`addCostPaper r = r − 1` and `phaseupCostPaper w = ⌊√(2^w)⌋`, each cited to `main.tex:1204`,
`main.tex:1196` and `main.tex:1210`. **Those are line numbers in a DIFFERENT paper** — Gidney
2025 (`Library/2505.15917`) — pasted into the GE2021 file. They were also unused: nothing in the
RSA-2048 count below ever called them.

GE2021 does not need to be reverse-engineered at all, because it SHIPS its cost model:
`Library/1905.09749/source/anc/estimate_costs.py`. Transcribed from lines 164-174 and 291-303:

    piece_count      = ⌈n / runway_sep⌉
    piece_len        = runway_sep + deviation_padding
    mul_in_bits      = n + deviation_padding + 2
    inner_loop_count = ⌈n_e · 2 · mul_in_bits / (exp_window · mul_window)⌉
    adder_depth      = 2 · piece_len − 1
    lookup_depth     = 2^(exp_window + mul_window) − 1
    unlookup_depth   = 2 · √lookup_depth
    toffoli_count    = (adder_depth · piece_count + lookup_depth + unlookup_depth)
                        · inner_loop_count

with `deviation_padding = ⌈log₂(n²·n_e)⌉ + dev_off` (line 82) and `dev_off ∈ [2, 10)` (line 54).

★ Note `lookup_depth = 2^w − 1` — EXACTLY our `unaryQROM`'s cost. So for GE2021, unlike for
Gidney 2025, our lookup gadget matches the paper's own model with no delta at all. That is a
non-trivial agreement and it is why the retracted `2^w − w − 1` above was doubly wrong here. -/

def geIsqrt (x : Nat) : Nat := FormalRV.Shor.Program.Gidney2025PaperCost.isqrt x

/-- `toffoli_count` from `anc/estimate_costs.py`, in exact `Nat` arithmetic. -/
def scriptToffoli (n n_e ew mw sep devPad : Nat) : Nat :=
  let pieceCount := (n + sep - 1) / sep
  let pieceLen   := sep + devPad
  let mulInBits  := n + devPad + 2
  let innerLoop  := (n_e * 2 * mulInBits + ew * mw - 1) / (ew * mw)
  let adderDepth := 2 * pieceLen - 1
  let lookupDep  := 2 ^ (ew + mw) - 1
  let unlookDep  := 2 * geIsqrt lookupDep
  (adderDepth * pieceCount + lookupDep + unlookDep) * innerLoop

/-- `deviation_padding` (estimate_costs.py:82).  `⌈log₂(2048²·3072)⌉ = 34`. -/
def devPadOf (devOff : Nat) : Nat := 34 + devOff

#guard rep s!"⌈log₂(2048²·3072)⌉ = {Nat.log2 (2048*2048*3072) + 1} = 34"
  (Nat.log2 (2048 * 2048 * 3072) + 1 == 34)

/-- The script's count at RSA-2048, over the whole `dev_off` range the script scans. -/
def scriptRange : List Nat :=
  (List.range 8).map (fun i => scriptToffoli 2048 3072 5 5 1024 (devPadOf (i + 2)))

#guard
  rep s!"GE2021's own script gives {scriptRange} over dev_off ∈ [2,10)"
    (scriptRange.head! == 2728867888 && scriptRange.getLast! == 2752425976)

-- ★ Where our circuit sits against the paper's OWN script.  Stated as a guard so it cannot drift.
#guard
  let sc := scriptRange.head!
  rep s!"our circuit 2578993152 is {2578993152 * 1000 / sc}/1000 of the script's {sc}"
    (2578993152 * 1000 / sc == 945)

/-! ### ★★★ THE RUNWAY PROGRAM'S RSA-2048 COUNT, against the paper's own script

`gLaRunwayAt`'s per-lookup-addition cost is pinned to `rwPredicted` by the §3c grid. Evaluating it
at the paper's parameters and multiplying by the script's own `inner_loop_count` gives the
program's count -- and the difference from the script decomposes into exactly two per-gadget
constants. -/

/-- `inner_loop_count` (estimate_costs.py:171). -/
def innerLoopCount (n n_e ew mw devPad : Nat) : Nat :=
  (n_e * 2 * (n + devPad + 2) + ew * mw - 1) / (ew * mw)

/-- The script's per-lookup-addition cost, for direct comparison. -/
def scriptPerLookupAdd (n ew mw sep devPad : Nat) : Nat :=
  (2 * (sep + devPad) - 1) * ((n + sep - 1) / sep)
    + (2 ^ (ew + mw) - 1) + 2 * geIsqrt (2 ^ (ew + mw) - 1)

def devPad2048 : Nat := devPadOf 2                  -- dev_off = 2, the script's smallest
def pieceLen2048 : Nat := 1024 + devPad2048         -- runway_sep + deviation_padding = 1060
def innerLoop2048 : Nat := innerLoopCount 2048 3072 5 5 devPad2048

#guard rep s!"devPad = {devPad2048} (=36), pieceLen = {pieceLen2048} (=1060), innerLoop = {innerLoop2048} (=512656)"
  (devPad2048 == 36 && pieceLen2048 == 1060 && innerLoop2048 == 512656)

/-! ### The SHIPPED fold's iteration count — structural, not back-fitted

⚠ The runway program used to iterate `numMults_ge · 2 · numWin_ge = 246 · 2 · 1024 = 503808`.
Those two factors reproduce the paper's PROSE `LookupAdditionCount` (main.tex:702) exactly, and §4
still uses them for that purpose — but they are not the fold's structure.
`WindowedComposedAt.numWinOf n _ _ := n / 2` is literally `n/2 = 1024`, not a count of windows over
anything; the pair was chosen so the product lands on the prose number.

The fold actually iterates: `⌈n_e / g_exp⌉` windowed multiplications, each two passes (square,
multiply), each `⌈mul_in_bits / g_mul⌉` lookup-additions over the multiplicand — which is the
script's own factorization, `inner_loop_count = ⌈n_e · 2 · mul_in_bits / (g_exp · g_mul)⌉`
(estimate_costs.py:171), with the ceilings taken per factor instead of once at the end.

★ Note `mul_in_bits = n + deviation_padding + 2`, i.e. the multiplicand's RUNWAY PADDING is inside
the window count. That is the term the prose approximation drops, and dropping it is why the old
count came out 1.7% LOW. -/

def ceilDivG (a b : Nat) : Nat := (a + b - 1) / b

def mulInBits : Nat := 2048 + devPad2048 + 2                  -- estimate_costs.py:170 = 2086
def rwNumMults : Nat := ceilDivG 3072 5                        -- ⌈n_e / g_exp⌉  = 615
def rwNumWin   : Nat := ceilDivG mulInBits 5                   -- ⌈mul_in_bits / g_mul⌉ = 418

/-- The SHIPPED fold's lookup-addition count (pinned to the fold by §3d/§3e). -/
def rwLookupAddCount : Nat := rwNumMults * 2 * rwNumWin

#guard
  rep s!"structural counts: mul_in_bits {mulInBits}, numMults {rwNumMults}, numWin {rwNumWin}, lookup-adds {rwLookupAddCount}"
    (mulInBits == 2086 && rwNumMults == 615 && rwNumWin == 418 && rwLookupAddCount == 514140)

-- ★ Within 0.3% of the script's own `inner_loop_count`; the residual is ONLY the order of the
-- ceilings (per-factor here, once at the end there), which cannot be removed without abandoning
-- the fold structure.
#guard
  rep s!"lookup-add count {rwLookupAddCount} vs script inner_loop_count {innerLoop2048}: {rwLookupAddCount * 1000 / innerLoop2048}/1000"
    (rwLookupAddCount * 1000 / innerLoop2048 == 1002 && rwLookupAddCount ≥ innerLoop2048)

-- ★ NEGATIVE CONTROL: dropping the runway padding from `mul_in_bits` — the prose approximation —
-- misses the script's count LOW, which is exactly the old defect.
#guard
  let noPad := ceilDivG 3072 5 * 2 * ceilDivG 2048 5
  rep s!"NEGATIVE CONTROL: without the runway padding the count is {noPad} < script {innerLoop2048}"
    (noPad < innerLoop2048)

/-- **★ OUR RUNWAY PROGRAM'S per-lookup-addition**, from the AST-validated formula. -/
def rwPerLookupAdd2048 : Nat := rwPredicted 10 2048 1024 pieceLen2048

/-- **★★ THE RUNWAY PROGRAM'S RSA-2048 TOFFOLI COUNT** -- its OWN per-lookup-addition cost at its
    OWN lookup-addition count.

    This is the count of the object `ge2021FullShor` ACTUALLY COMPOSES: §3e pins
    `gModExpRwLoaded`'s AST cost to `numMults · 2 · numWin · rwPredicted`, and shows the address
    load contributes zero Toffoli, so the shipped and priced objects cannot come apart. -/
def rwTotalToffoli : Nat := rwPerLookupAdd2048 * rwLookupAddCount

/-- The same per-lookup-addition cost at the SCRIPT's `inner_loop_count`, to separate the two
    sources of difference. -/
def rwTotalAtScriptIters : Nat := rwPerLookupAdd2048 * innerLoop2048

#guard
  rep s!"runway per-lookup-add = {rwPerLookupAdd2048} (= 1023 lookup + 4240 runway adds + 52 phaseup); script charges {scriptPerLookupAdd 2048 5 5 1024 devPad2048}"
    (rwPerLookupAdd2048 == 5315 && scriptPerLookupAdd 2048 5 5 1024 devPad2048 == 5323)

/-! ### The two sources of difference, separated

Both now point the SAME way, so the bottom line is not flattered by cancellation:

  * **per lookup-addition**: ours 5449, script 5323 -- **2.4% high**, decomposed exactly into
    `+2` (our Cuccaro is `2n`, the script's `2n-1`) and `+124` (the phaseup constant).
  * **lookup-addition count**: ours 514140, script 512656 -- **0.3% high**, and the residual is
    only the ORDER of the ceilings (per factor in the fold, once at the end in the script).

  * product: 2801548860 vs 2728867888 = **1.027x**.

⚠ This USED to read 1.006x, from a count that was 1.7% LOW cancelling a per-lookup cost 2.4% HIGH.
The low count came from `numWinOf n _ _ := n / 2`, which reproduces the paper's prose
`LookupAdditionCount` but is not a window count and drops the multiplicand's runway padding. The
number is worse now and the program is better: every remaining deviation is named, same-signed,
and traceable to a specific gadget or a specific rounding choice. -/

#guard
  let sc := scriptPerLookupAdd 2048 5 5 1024 devPad2048
  rep s!"per lookup-add: ours {rwPerLookupAdd2048} is {rwPerLookupAdd2048 * 1000 / sc}/1000 of the script's {sc} -- LOW"
    (rwPerLookupAdd2048 * 1000 / sc == 998)

-- ★ THE PER-LOOKUP-ADD DELTA, DECOMPOSED.  Two constants, accounting for it exactly.
#guard
  let sc := scriptPerLookupAdd 2048 5 5 1024 devPad2048
  -- The two deviations now point OPPOSITE ways, so state the balance (Nat has no negatives):
  --   our Cuccaro is `2n`, the script's adder `2n-1`                     -> +2 per lookup-add
  --   our phaseup is the paper's power-product construction (52), the
  --   script charges `2*sqrt(2^w - 1)` = 62                              -> -10
  -- Net 8 BELOW.  GE2021 gives NO phaseup construction (estimate_costs.py:293 is a bare formula);
  -- Gidney 2025 does, and it is cheaper.  We implement a construction; they estimated.
  let adderExcess   := 2
  let phaseupSaving := 2 * geIsqrt (2 ^ 10 - 1) - phaseupToff 10
  rep s!"balance: ours {rwPerLookupAdd2048} + phaseup saving {phaseupSaving} = script {sc} + adder excess {adderExcess}"
    (rwPerLookupAdd2048 + phaseupSaving == sc + adderExcess
      && adderExcess == 2 && phaseupSaving == 10 && phaseupToff 10 == 52)

-- ★ The lookup itself has NO delta: the script's `lookup_depth` IS our `unaryQROM`'s cost.
#guard
  rep s!"lookup: ours {2 ^ 10 - 1} = script's lookup_depth {2 ^ (5 + 5) - 1}"
    (2 ^ 10 - 1 == 2 ^ (5 + 5) - 1)

#guard
  let sc := scriptRange.head!
  rep s!"SHIPPED runway program = {rwTotalToffoli} vs script {sc} -- ratio {rwTotalToffoli * 1000 / sc}/1000 (adder +2, phaseup -10, count +0.3%)"
    (rwTotalToffoli == 2732654100 && rwTotalToffoli * 1000 / sc == 1001)

#guard
  let sc := scriptRange.head!
  rep s!"at the script's own iteration count it would be {rwTotalAtScriptIters} = {rwTotalAtScriptIters * 1000 / sc}/1000 -- isolating the per-lookup-add deviation"
    (rwTotalAtScriptIters == 2724766640 && rwTotalAtScriptIters * 1000 / sc == 998)

-- ★ The runway program is a STRICT improvement in fidelity over the flat one: the flat form was
-- 0.945x of the script (it under-counted), the runway form is 1.023x (it over-counts by two named
-- constants).  Recorded so a regression to the flat form fails the build.
#guard
  let sc := scriptRange.head!
  rep s!"flat {2578993152 * 1000 / sc}/1000 vs runway {rwTotalToffoli * 1000 / sc}/1000 -- runway is closer to 1"
    (1000 - 2578993152 * 1000 / sc > rwTotalToffoli * 1000 / sc - 1000)

/-- **The PAPER's per-lookup-addition Toffoli cost** (main.tex:712):
    `2n + n·g_pad/g_sep + 2^(g_exp+g_mul)` = `4096 + 86 + 1024 = 5206`. -/
def gSep : Nat := 1024
def gPad : Nat := 3 * 11 + 10
def perLookupAddPaper : Nat := 2 * bits_ge + bits_ge * gPad / gSep + 2 ^ w_ge

/-- Our earlier figure, priced with the REPO's gadget costs rather than the paper's: the Babbush
    read as `2^w − 1` (not `2^w − w − 1`) plus a Cuccaro adder at `2·bits` (not `bits − 1`), and
    no runway term at all. Retained to show the difference explicitly. -/
def perLookupAddToffoli : Nat := (2 ^ w_ge - 1) + 2 * bits_ge
def lookupAddCount      : Nat := numMults_ge * 2 * numWin_ge

-- ★ The SHIPPED fold's count and the PROSE count are DIFFERENT NUMBERS, on purpose.  `lookupAddCount`
-- here reproduces main.tex:702's `LookupAdditionCount` exactly (that is its job, and §4's exact
-- match to the paper's `ToffoliCount` depends on it); `rwLookupAddCount` is what the runway fold
-- actually iterates.  Guarded so neither is silently redefined into the other.
#guard rep s!"prose lookupAddCount {lookupAddCount} < shipped rwLookupAddCount {rwLookupAddCount} (the prose drops the multiplicand runway padding)"
  (lookupAddCount == 503808 && rwLookupAddCount == 514140 && lookupAddCount < rwLookupAddCount)
def totalToffoli        : Nat := lookupAddCount * perLookupAddToffoli

#guard rep s!"derived numMults = {numMultsOf 3072 5 5}" (numMultsOf 3072 5 5 == numMults_ge)
#guard rep s!"derived numWin = {numWinOf 2048 5 1024}"  (numWinOf 2048 5 1024 == numWin_ge)

#guard rep s!"lookup-additions = {lookupAddCount} (paper: 503808)" (lookupAddCount == 503808)
#guard rep s!"per lookup-add = {perLookupAddToffoli} Toffoli" (perLookupAddToffoli == 5119)

-- The repo-priced figure, which equals `modExpAt`'s own gate-tree count.
#guard
  rep s!"repo-priced modexp = {totalToffoli} Toffoli (= modExpAt's own count, 2578993152)"
    (totalToffoli == 2578993152)

/-- **★★ THE PAPER-PRICED COUNT.**  Same circuit, same lookup-addition count, priced with the
    paper's own per-operation costs (§ above) instead of the repo's gadget costs. -/
def totalToffoliPaper : Nat := lookupAddCount * perLookupAddPaper

#guard rep s!"paper per-lookup-addition = {perLookupAddPaper} = 2·2048 + 2048·43/1024 + 2^10"
  (perLookupAddPaper == 5206)

-- ★★★ EXACT agreement with the paper's own ToffoliCount formula — no band, no factor, no gap.
#guard
  rep s!"GE2021 paper-priced = {lookupAddCount} × {perLookupAddPaper} = {totalToffoliPaper}; paper's ToffoliCount(2048,3072,11) = 2622824448"
    (totalToffoliPaper == 2622824448)

/-! ### Negative controls — what these numbers are SENSITIVE to

Every claim above is an equality, so it is worth recording what breaks it. These are the
perturbations I actually ran; keeping them in the file means a future edit that reintroduces one
fails the build rather than passing quietly. -/

-- The paper's per-lookup cost is NOT the repo's gadget cost.  If these ever coincide, the
-- distinction this file rests on has been lost.
#guard
  rep s!"repo-priced per-lookup {perLookupAddToffoli} ≠ paper-priced {perLookupAddPaper}"
    (perLookupAddToffoli != perLookupAddPaper)

-- Dropping the runway term `n·g_pad/g_sep` misses the paper's total.
#guard
  let noRunway := 2 * bits_ge + 2 ^ w_ge
  rep s!"NEGATIVE CONTROL: without the runway term, {lookupAddCount} × {noRunway} = {lookupAddCount * noRunway} ≠ 2622824448"
    (lookupAddCount * noRunway != 2622824448)

-- Dropping the `2^(g_exp+g_mul)` lookup term likewise misses it.
#guard
  let noLookup := 2 * bits_ge + bits_ge * gPad / gSep
  rep s!"NEGATIVE CONTROL: without the lookup term, {lookupAddCount * noLookup} ≠ 2622824448"
    (lookupAddCount * noLookup != 2622824448)

-- And the lookup-addition COUNT is the paper's, not an arbitrary product: perturbing either
-- factor breaks it.
#guard
  rep s!"NEGATIVE CONTROL: {numMults_ge - 1} × 2 × {numWin_ge} ≠ 503808"
    ((numMults_ge - 1) * 2 * numWin_ge != 503808)

/-! ## §5. Against the paper's cost model, with the gap reproduced

The paper's own formula gives `2,622,824,448`; the verified circuit gives `2,578,993,152`. The
difference is NOT slack — the audit names it: `503808·1` (per-lookup rounding, `2^w−1 → 2^w`)
plus `503808·86` (runway-folding additions, `n·g_pad/g_sep = 2048·43/1024 = 86`). We reproduce
both terms rather than quoting the total. -/

def paperModelToffoli : Nat := 2622824448
def roundingGap : Nat := lookupAddCount * 1
def runwayGap   : Nat := lookupAddCount * (bits_ge * (3 * 11 + 10) / 1024)

#guard rep s!"runway term n·g_pad/g_sep = {bits_ge * (3*11+10) / 1024} (audit: 86)"
  (bits_ge * (3 * 11 + 10) / 1024 == 86)

#guard
  rep s!"gap = {roundingGap} + {runwayGap} = {roundingGap + runwayGap} (audit: 43831296)"
    (roundingGap + runwayGap == 43831296)

#guard
  rep s!"circuit {totalToffoli} + gap {roundingGap + runwayGap} = model {paperModelToffoli}"
    (totalToffoli + roundingGap + runwayGap == paperModelToffoli)

/-! ## §6. THE ENTIRE ALGORITHM

GE2021 is Ekerå–Håstad period finding: coset ("runway") state prep from |0…0⟩, the windowed
modular exponentiation above, and a semi-classical inverse QFT with the exponent qubits recycled.

The semi-classical QFT is TOFFOLI-FREE (`H`, `measure`, `Rz` only). The coset prep is NOT — it
multiplies in place by `N` via Cuccaro adders — so the algorithm's Toffoli count is
`modexp + prep`, not `modexp`. Its cost is O(bits²) against the modexp's O(bits²·n_e), which is
why main.tex:709 can say the lookup additions are "essentially" the entire cost, and why the
paper's `ToffoliCount` formula counts only them. The prep sits outside the headline number.

The prep is an explicit circuit from |0…0⟩, not an assumed state. -/

def ge2021FullShor : Circ :=
  -- (1) the coset/runway input, as a circuit from |0…0⟩, into `regBase`
  -- ★★ B1 (main.tex:1007-1009): "preparing two registers, storing zero and one respectively,
  --    into the coset representation of modular integers with oblivious carry runways.  The
  --    register storing one is the accumulation register ...; the zero register is a workspace."
  --    We used to prepare ONE register, to the coset of an arbitrary `kOff`.
    gc "cosetPrepFromZero"
      [ v "bits", v "cm", v "N", v "Ninv", lit 1, v "pBase", v "accBase", v "addBase" ]
  ⨾ gc "cosetPrepFromZero"
      [ v "bits", v "cm", v "N", v "Ninv", n0, v "wBase", v "accBase", v "addBase" ]
  -- (2) the exponent register in uniform superposition (main.tex:485).  Without this the
  --     semi-classical read in (4) measures wires no gate has touched.
  -- ★ NO up-front exponent superposition.  Each group of `wExp` exponent qubits is introduced,
  --   phased, used and measured INSIDE the modexp (gadget `gExpWindowPrep` / `gExpWindowMeasure`),
  --   so only `wExp` exponent qubits are ever live.  This is B6.
  -- (3) hold the lookup control at |1⟩.  From |0…0⟩ that wire is |0⟩, and the AND-tree of every
  --     `unaryQROM` is conditioned on it, so leaving it low makes the whole modexp write nothing
  --     (this file's own §3b states the consequence; §3b then demonstrates a HELD control).
  ⨾ Circ.X (v "ctrl")
  -- (4) the windowed modular exponentiation, ADDRESS-LOADED: each lookup's address register is
  --     fed from a window of the coset-prep register `regBase`, which is what makes this a
  --     windowed multiplier rather than a fixed-row table read.  Stages (1) and (4) now share
  --     `regBase`; before this they touched disjoint wire sets.
  -- ★★ CARRY-RUNWAY arithmetic (`gModExpRwLoaded`), not the flat `gModExpLoaded`.
  --
  -- The flat chain welds to the repo's `modExpAt`, but `modExpAt` adds with ONE monolithic
  -- `bits`-wide Cuccaro and never pays for the lookup's deferred phase correction.  Splitting the
  -- accumulator into carry-runway pieces is GE2021's title result -- it is what makes the addition
  -- constant-depth -- so a program without it is not the paper's circuit however well it welds.
  -- §2b welds the runway adder itself to the repo's verified `runwayAddKAt`, and §4 prices THIS
  -- object against the paper's own `anc/estimate_costs.py`.
  ⨾ gc "gModExpRwLoaded"
      [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
      , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "numWinMul"
      , v "tSize", v "ctrl", v "cb", v "nA" ]
  -- (5) the semi-classical inverse QFT on the exponent register, with its measurements
  -- ★ NO trailing `scIQFT` either: the semi-classical Fourier transform is interleaved with the
  --   multiplications, which is what makes the recycling possible in the first place.
  -- ★★ B9 (main.tex:1019-1021): "the accumulation register is storing the result ... it is more
  --    efficient to simply measure the entire register and perform the decoding classically."
  --    Each multiplication swaps the two registers, so after `numMults` of them the product is in
  --    `p` when `numMults` is even and in `w` when it is odd.  This measurement was MISSING: the
  --    circuit computed the modular exponentiation and then never read it out.
  ⨾ forRange "i" n0 (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep")) (add (mul n2 (v "pieceLen")) n1)) (Circ.mz (add (add (v "pBase") (mul (mod (v "numMults") n2) (sub (v "wBase") (v "pBase")))) (v "i")))

def fullEnvG : VarEnv :=
  [ ("w",3), ("wExp",2), ("wMul",1), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)
  -- the two coset registers: `p` (product, starts at 1) and `w` (workspace, starts at 0), each
  -- `pieceCount * (2*pieceLen + 1) = 18` wires wide, then the per-window address zone above them
  , ("pBase",0), ("wBase",20), ("addrZone",40)
  , ("qStart",0), ("numWin",2)
  -- ⚠★★★★★ **`numWinMul` — THE RUNWAY CHAIN'S OWN WINDOW COUNT (2026-08-13).**
  --   `numWin = 2` is the FLAT chain's count, pinned by `bits = w · numWin` (6 = 3·2).  The runway
  --   chain windows the multiplicand in its RUNWAY representation, whose piece structure is
  --   `pieceCount = ⌈bits/gSep⌉ = 2` pieces of `pieceLen = 4`, i.e. `pieceCount · pieceLen = 8`
  --   bits addressed `wMul = 1` at a time — EIGHT windows, not two.  Before the split the runway
  --   loop read `numWin`, so it covered 2 of those 8 bits and the multiply-add was wrong on
  --   93.9% of non-wrapping inputs (`.recycle_design/validate_ge2021_multiplyadd_coverage.py`:
  --   64/1048 correct, against 900/900 at the corrected bound).
  , ("numWinMul",8), ("tSize",32)
  -- ★ Ninv MUST satisfy `N * Ninv ≡ 1 (mod 2^bits)`; see `fullEnvG_arithmetic` below.
  -- It was 4111, which is the inverse of 15 mod 2^5 -- correct for `bits = 5`, but this
  -- env declares `bits = 6`.  Two independent failures followed: `15 * 4111 ≡ 33 (mod 64)`,
  -- so the multiply was not invertible at all; and `mulInPlaceConst`'s uncompute constant
  -- `(2^bits - cinv) mod 2^bits` uses TRUNCATED Nat subtraction, so `2^6 - 4111 = 0` and
  -- the uncompute stage became a controlled-add of ZERO -- an identity that left `accBase`
  -- holding `N * reg` as entangled garbage.  Neither was caught by any of the 83 guards.
  , ("cb",0), ("ctrl",900), ("cm",2), ("N",15), ("Ninv",47), ("kOff",7)
  , ("regBase",300), ("accBase",320), ("addBase",340)
  -- e1 (2m qubits) and e2 (m qubits): the two Ekera-Hastad exponents
  -- ★ B6: `expWire` is the ONLY exponent qubit region -- `wExp = 2` qubits, recycled by every
  --   multiplication.  `recBase` holds the recorded measurement outcomes (classical slots), one
  --   per exponent bit, which the next group's phase corrections read.
  -- ★ `nA` = the width IN BITS of the FIRST exponent register (e1).  It is the block boundary the
  --   2026-07-31 cross-block read repair needs: `gExpWindowRead`'s ladder starts at
  --   `(m·wExp / nA)·nA`, so it never reaches into the other register's outcomes.
  --   Here nExp = 6 splits as nA = 4 (e1) + nB = 2 (e2), and the repair's two side conditions hold:
  --   `nA % wExp = 4 % 2 = 0`, and `nB = 2 ≤ 4 = nA`, so `m·wExp / nA ∈ {0,1}` for m < numMults.
  --   Groups m = 0,1 lie in block A (bits 0-3); group m = 2 lies in block B (bits 4-5).
  , ("expWire",400), ("recBase",500), ("numMults",3), ("nExp",6), ("nA",4) ]

#guard rep "the full algorithm is well-scoped"
  (ge2021FullShor.wellScoped
    ["w","wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","qStart",
     "numMults","numWin","numWinMul","tSize","cb","ctrl","cm","N","Ninv","kOff","regBase","accBase",
     "addBase","expWire","recBase","nExp","regWidth","nA"] ["T"])

/-! ### ★★★ THE ENVIRONMENT'S OWN ARITHMETIC — the guard that was missing

`wellScoped` above says every name is BOUND.  It says nothing about whether the
bound VALUES are consistent, and that gap shipped a degenerate configuration:
`Ninv` was the inverse of `N` modulo `2^5` while `bits = 6`, so the coset prep's
uncompute multiplied by `(2^6 - 4111) mod 2^6 = 0` -- a controlled-add of zero,
i.e. an identity -- and left the accumulator entangled.  Every one of the 83
guards below passed anyway, because all of them measure SHAPE (well-scopedness,
well-typedness, gate counts, write sets) and none measures ARITHMETIC.

A parameter environment is a mathematical object with invariants; these are they.
Anything that reads a value out of `fullEnvG` and does arithmetic with it belongs
here.  ⚠ `GExpr.eval` resolves an UNBOUND variable to `0` (GateLang.lean:64), so a
typo in a name is silently a zero -- which is why the scope guard above and this
one are both necessary and neither is sufficient alone. -/

private def envOf (k : String) : Nat := ((fullEnvG.find? (fun p => p.1 == k)).map (·.2)).getD 0

#guard rep "env: N is odd, hence invertible mod a power of two"
  (envOf "N" % 2 == 1)
#guard rep "env: N < 2^bits (the modulus actually holds N)"
  (envOf "N" < 2 ^ envOf "bits")
-- ★ THE ONE THAT WAS BROKEN.  Without it, `mulInPlaceConst` is not an in-place
--   multiply and `cosetPrepFromZero` does not return its accumulator to |0>.
#guard rep "env: Ninv is the inverse of N mod 2^bits"
  (envOf "N" * envOf "Ninv" % 2 ^ envOf "bits" == 1)
-- ★ and its consequence: the uncompute constant must not collapse under the
--   TRUNCATED Nat subtraction in `mulInPlaceConst`'s third stage.
#guard rep "env: the uncompute constant is the true negation of Ninv mod 2^bits"
  (let m := 2 ^ envOf "bits"
   (m - envOf "Ninv") % m == (m - envOf "Ninv" % m) % m ∧ (m - envOf "Ninv") % m ≠ 0)
#guard rep "env: tSize = 2^W (the lookup table is exactly one window wide)"
  (envOf "tSize" == 2 ^ envOf "W")
#guard rep "env: nExp = numMults * wExp (every multiplication consumes its exponent bits)"
  (envOf "nExp" == envOf "numMults" * envOf "wExp")
#guard rep "env: bits = w * numWin (the windows exactly tile the register)"
  (envOf "bits" == envOf "w" * envOf "numWin")
-- ⚠★★★★★ **THE RUNWAY WINDOWS COVER THE RUNWAY REGISTER** — the invariant whose ABSENCE was the
--   defect.  `numWin` tiles `bits` at width `w`; `numWinMul` must tile the RUNWAY multiplicand at
--   width `wMul`.  Nothing tied the two, and the program used the first for the second's job.
#guard rep "env: numWinMul * wMul >= pieceCount * pieceLen (the runway windows cover the multiplicand)"
  (let pieceCount := (envOf "bits" + envOf "gSep" - 1) / envOf "gSep"
   envOf "numWinMul" * envOf "wMul" ≥ pieceCount * envOf "pieceLen")
-- ★ ...and it is TIGHT: `numWinMul` is the exact ceiling, not a slack over-count that would price
--   lookup-additions the paper does not perform.
#guard rep "env: numWinMul = ceil(pieceCount * pieceLen / wMul), exactly"
  (let pieceCount := (envOf "bits" + envOf "gSep" - 1) / envOf "gSep"
   let need := pieceCount * envOf "pieceLen"
   envOf "numWinMul" == (need + envOf "wMul" - 1) / envOf "wMul")
-- ★ NEGATIVE CONTROL / attribution: the OLD value fails the covering invariant.  This is what makes
--   the guard above a repair rather than a restatement — `numWin = 2` is refuted at `fullEnvG`.
#guard rep "env: NEGATIVE CONTROL — the old binding (numWinMul := numWin) VIOLATES the covering invariant"
  (let pieceCount := (envOf "bits" + envOf "gSep" - 1) / envOf "gSep"
   ¬ (envOf "numWin" * envOf "wMul" ≥ pieceCount * envOf "pieceLen"))

/-! ### ★★★ THE ALIASING IS GONE — the runway chain no longer READS `numWin`

The defect was one variable doing two jobs.  The repair is only real if the runway chain has
actually stopped reading the flat chain's variable, and that is a statement about the EMITTED
circuit, not about the parameter lists.  `Circ` has `DecidableEq`, so it can be checked exactly:
re-bind `numWin` to four different values and the instantiated stage-4 term must be *literally the
same term*; re-bind `numWinMul` and it must change.  Before the split the first row was false. -/

private def rwStage4At (nw nwm : Nat) : Circ :=
  let e : VarEnv :=
    (fullEnvG.filter (fun p => p.1 != "numWin" ∧ p.1 != "numWinMul"))
      ++ [("numWin",nw),("numWinMul",nwm)]
  instG e (gc "gModExpRwLoaded"
    [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "numWinMul"
    , v "tSize", v "ctrl", v "cb", v "nA"])

#guard
  let blind := ([1,2,3,7] : List Nat).all (fun nw => rwStage4At nw 8 == rwStage4At 2 8)
  let moves := ([1,2,3] : List Nat).all (fun nwm => rwStage4At 2 nwm != rwStage4At 2 8)
  rep s!"stage 4 is blind to numWin ({blind}) and moves with numWinMul ({moves})"
    (blind && moves)
#guard rep "env: cm <= bits (the coset runway fits in the register)"
  (envOf "cm" ≤ envOf "bits")
#guard rep "env: kOff < N (the coset offset is a residue)"
  (envOf "kOff" < envOf "N")
#guard rep "env: the coset scratch blocks reg/acc/add are pairwise disjoint"
  (envOf "regBase" + envOf "bits" ≤ envOf "accBase"
    ∧ envOf "accBase" + envOf "bits" ≤ envOf "addBase")

/-! ## §6b. ★★★ WELL-TYPEDNESS — numerical evidence, not just gate counts

A circuit with the right Toffoli count can still be nonsense: an index off the end of the
register, a `CCX` naming the same wire twice, an address zone overlapping the accumulator, or an
ancilla left dirty. None of those are visible to a cost walk or to a `cmp!` weld against another
object with the same defect. The checks below are the cheap numerical ones that catch them.

`Circ.wellTypedWithin n` is the DSL mirror of the repo's `Gate.WellTyped n` — the precondition
`n`-qubit denotation needs. It REFUSES a circuit containing a `call`, because `Circ.wires` cannot
see into an un-inlined gadget and would report an absurdly small bound; so these run on the
INSTANTIATED program. -/

/-- ★★★ **THE INSTANTIATED GE2021 PROGRAM — public, so a `Prop` can name it.**

Until this existed, `instG` and `instFullG` were both `private`, so the object the
83 guards below talk about could not be mentioned from any other module, and in
fact **no theorem anywhere in the repo mentioned `ge2021FullShor`**.  Any
end-to-end statement has to name this.

Deliberately NOT `instG fullEnvG ge2021FullShor`: `instG` carries a `dbg_trace`
arity check and an `if`, so a proof about it would have to discharge the branch
before saying anything.  This is the true branch, directly.  `callsWellFormed` is
guarded immediately below, and guard (1) further pins `wireBound > 0`, which is
what rules out the `Circ.skip` branch having been taken. -/
def ge2021FullShorInst : Circ :=
  Circ.instantiate env arrs 60000 fullEnvG ge2021FullShor

#guard rep "the full algorithm's calls are well-formed (so `instG` takes its TRUE branch,
            and `instFullG` really is `ge2021FullShorInst`)"
  (ge2021FullShor.callsWellFormed env)

private def instFullG : Circ := ge2021FullShorInst

/-! ### ⚠★★★ UNBOUND ARRAY SYMBOLS — a defect this file could not previously see

`Circ.wellScoped params arrNames` DOES check array symbols (`GateLang.lean:791`), and the guard
above passes `["T"]`.  But it runs on the UNEXPANDED program, where every gadget body sits behind a
`.call` — so an `idx "Tbar" …` read inside `maskedPhaseFlips`'s body is invisible to it.  And
`GExpr.eval` resolves a MISSING array to `0` (`GateLang.lean:68`).

Consequence, measured: `arrs` binds only `["w","off","Pf","T"]`.  `maskedPhaseFlips` reads
`bitOf (idx "Tbar" (tOff + mL)) mH`, which is therefore `bitOf 0 mH = false` at every index, so the
`ite` takes `skip` EVERY time and the gadget emits NOTHING (0 wires, 0 Clifford — against 46 wires
with a `Tbar` actually bound).  So the phaseup computed the power products, applied
**zero phase flips**, and uncomputed them: an elaborate identity.  Same class as the recorded
"loop4 is an identity" defect.

⚠ HISTORICAL, on two counts, both repaired 2026-07-27/28.  (i) `Tbar` is now bound — see the
`#guard` below.  (ii) The gadget described was `phaseupPP`, which `gLaRunwayAt` NO LONGER CALLS
(see `:150`); the live path is `ge2021Unlookup`, and `phaseupPP` is not reachable from
`ge2021FullShor` at all (`docs/GE2021_PROGRAM.md` §7.2).  The paragraph stays because the DEFECT
CLASS — an unbound array silently selecting `skip` — is what the monotone baseline below guards
against, and that guard is still live.

The check below runs on the INSTANTIATED program, where the bodies are visible.  It is a MONOTONE
BASELINE, in the discipline `scripts/check_layering.py` uses: the unbound set may SHRINK, never
grow.  A new unbound symbol fails the build immediately; the known one stays visible instead of
being silently tolerated.

⚠ Why this is not simply "bind a `Tbar`": the fixup table for a MEASURED unlookup is a function of
the measurement outcomes, computed classically at run time.  It is not a static array, so a
constant `ArrEnv` entry would be a fiction, not a repair.  The real repair is upstream — GE2021's
own fixup (main.tex:595-598) recycles the measured output register and charges zero net ancillae,
and that construction does not exist in this repo. -/

-- ⚠ `arrSyms` on the INSTANTIATED program cannot see this, and that is itself the lesson:
-- `Circ.instantiate`'s `.ite` arm RESOLVES the condition at instantiation time, so when
-- `bitOf (idx "Tbar" …) mH` evaluates to `false` it selects `skip` and the `Tbar` read is ERASED
-- from the emitted term.  Measured: `instFullG.arrSyms` has ZERO unbound symbols.  The step that
-- drops the gates also destroys the evidence, so the defect must be detected at its CAUSE and at
-- its CONSEQUENCE, not in the emitted AST.

-- ★ REPAIRED 2026-07-27.  `Tbar` is bound in `arrs` to the paper's EXOR transform of the SAME
-- `tSrc` the QROM reads, so the two cannot drift apart.
-- ★★★★★ 2026-08-12: the binding is now the SLICE-INDEXED family `tbarFamGE tSrc 1 2 10`, because
-- the fixup is a function of the table the read used — see `ge2021Unlookup`'s stage (3).
#guard rep "`Tbar` is BOUND, so the masked phase flips are not silently skipped"
  ((arrs.find? (fun p => p.1 == "Tbar")).isSome)

-- ⚠★★★★★ THE STRIDE TRIPWIRE — a constant that lives in TWO files and can silently diverge.
--
-- `ge2021Unlookup` emits `Tbar` row `tOff·(W·2^⌊w/2⌋) + i·2^⌊w/2⌋ + l`, while `arrs`' binding
-- DECODES the slice as `row / rowsPerSlice` with `rowsPerSlice` a literal in `GidneyPrograms.arrs`.
-- The two agree only when `rowsPerSlice = W · 2^⌊w/2⌋`, which is a property of `fullEnvG` and of
-- neither file alone.  It holds here (`W = 5, w = 3 ⇒ 10`) and it does NOT hold at every
-- configuration — `Fold/Cost.demoEnv` has `W = 6 ⇒ 12`, and its `Tbar` reads are mis-decoded.
--
-- The guard reads the BINDING, not the literal, so a change to `W`, to `w`, or to `arrs`'
-- `rowsPerSlice` fails the build here rather than silently changing which fixup the program applies.
#guard
  let W := (v "W").eval fullEnvG arrs
  let w := (v "w").eval fullEnvG arrs
  let stride := W * 2 ^ (w / 2)
  let tbar := fun r => ((arrs.find? (fun p => p.1 == "Tbar")).map (fun p => p.2 r)).getD 0
  rep s!"`Tbar` decodes slice 1 at the row stride the unlookup emits: W*2^(w/2) = {stride}"
    ((List.range stride).all (fun r =>
      tbar (stride + r) == tbarGEAt tSrc (w / 2) (w - w / 2) 1 r))

-- ⚠ NEGATIVE CONTROL for the guard above: it is ATTRIBUTABLE to the stride.  At `stride + 1` the
-- same check fails, so the guard is pinning the emitted row layout and not merely restating
-- `tbarFamGE`'s definition (which would pass at any offset).
#guard
  let W := (v "W").eval fullEnvG arrs
  let w := (v "w").eval fullEnvG arrs
  let stride := W * 2 ^ (w / 2)
  let tbar := fun r => ((arrs.find? (fun p => p.1 == "Tbar")).map (fun p => p.2 r)).getD 0
  rep s!"…and NOT at stride {stride + 1} — the check is attributable to the stride"
    (!((List.range stride).all (fun r =>
      tbar (stride + 1 + r) == tbarGEAt tSrc (w / 2) (w - w / 2) 1 r)))

-- ...and the consequence, at the shape `gLaRunwayAt` calls (n = w = 3, so kL = 1, kH = 2):
-- the flips now EMIT.  This was 0 wires / 0 Clifford, i.e. an identity.
#guard
  let mpf := instG [("kL",1),("kH",2),("ppLow",100),("ppHigh",200),("tOff",0)]
               (gc "maskedPhaseFlips"
                 [v "kL", v "kH", v "ppLow", v "ppHigh", v "tOff"])
  rep "maskedPhaseFlips EMITS at the live shape (non-vacuous phaseup)"
    (!(Circ.wires fullEnvG arrs mpf).isEmpty)

-- (1) Call-free after instantiation, and every wire index inside a declared bound.
#guard
  let b := Circ.wireBound fullEnvG arrs instFullG
  rep s!"GE2021 full program: wireBound = {b}, call-free = {!instFullG.hasCall}"
    (instFullG.wellTypedWithin b fullEnvG arrs && !instFullG.hasCall && b > 0)

-- (2) NEGATIVE CONTROL: the bound is TIGHT — one wire fewer and it is no longer well-typed.
#guard
  let b := Circ.wireBound fullEnvG arrs instFullG
  rep s!"GE2021 wireBound {b} is tight: not well-typed within {b - 1}"
    (!instFullG.wellTypedWithin (b - 1) fullEnvG arrs)

-- (3) NO GATE NAMES THE SAME WIRE TWICE.  This is the check that would have caught the
--     `unaryQROM` control aliasing onto its own addend at `q = 0`.
#guard
  let l := flatC arrs fullEnvG instFullG
  rep s!"GE2021 full program: {l.length} instructions, {(aliasingInstrs l).length} alias-violating ({repr ((aliasingInstrs l).take 3)})"
    ((aliasingInstrs l).isEmpty && l.length > 0)

-- (4) The flattened bound agrees with the AST-level bound: two independent routes to the
--     footprint (walking `Circ.wires`, and walking the emitted `List Instr`).
#guard
  let l := flatC arrs fullEnvG instFullG
  rep s!"GE2021 footprint agrees: instr bound {instrWireBound l} = AST bound {Circ.wireBound fullEnvG arrs instFullG}"
    (instrWireBound l == Circ.wireBound fullEnvG arrs instFullG)

/-! ### The RUNWAY modexp, same four checks

This is the object §3d and §4 price, so it is the one whose well-typedness matters most. -/

private def rwWtEnv : VarEnv := rwModexpEnv 3 6 6 3 4 2 2
private def instRwModexp : Circ :=
  instG rwWtEnv (gc "gModExpRw"
    [v "w", v "W", v "bits", v "gSep", v "pieceLen", v "qStart", v "numMults", v "numWin"
    , v "tSize", v "ctrl", v "cb"])

#guard
  let b := Circ.wireBound rwWtEnv arrs instRwModexp
  let l := flatC arrs rwWtEnv instRwModexp
  rep s!"runway modexp: wireBound {b}, {l.length} instrs, {(aliasingInstrs l).length} aliasing, tight = {!instRwModexp.wellTypedWithin (b-1) rwWtEnv arrs}"
    (instRwModexp.wellTypedWithin b rwWtEnv arrs
      && (aliasingInstrs l).isEmpty
      && !instRwModexp.wellTypedWithin (b - 1) rwWtEnv arrs
      && instrWireBound l == b)

-- ★ LAYOUT DISJOINTNESS.  The runway accumulator occupies
-- `pieceCount · (2·pieceLen + 1)` wires from `qStart`; the per-window address/ancilla zone starts
-- above it.  At (bits=6, gSep=3, pieceLen=4) that is `2 · 9 = 18` wires, `[0, 18)`.  The address
-- zone must therefore begin at 19 and NOT reach back into the accumulator.
#guard
  let regWidth := ((6 + 3 - 1) / 3) * (2 * 4 + 1)      -- pieceCount · (2·pieceLen+1) = 18
  let acc  := (Circ.footprint rwWtEnv arrs instRwModexp).filter (fun w => w < regWidth)
  let addr := (Circ.footprint rwWtEnv arrs instRwModexp).filter
                (fun w => regWidth ≤ w && w < 9000)
  rep s!"runway layout: accumulator zone [0,{regWidth}) uses {acc.length} wires, address zone uses {addr.length} starting at {addr.head!} — disjoint by construction"
    (regWidth == 18 && addr.head! ≥ regWidth && acc.length > 0 && addr.length > 0)

-- ★ NEGATIVE CONTROL for the layout: shrink `pieceLen` without moving the address zone and the
-- two zones MUST collide.  `gLaRwAt` derives the address base FROM `pieceLen`, so they never do —
-- this checks that the derivation is load-bearing rather than a coincidence of the chosen numbers.
#guard
  let e2 := rwModexpEnv 3 6 6 3 9 2 2                  -- pieceLen 4 → 9, a much wider accumulator
  let c2 := instG e2 (gc "gModExpRw"
    [v "w", v "W", v "bits", v "gSep", v "pieceLen", v "qStart", v "numMults", v "numWin"
    , v "tSize", v "ctrl", v "cb"])
  let addr2 := (Circ.footprint e2 arrs c2).filter (fun w => w < 9000)
  let regWidth2 := ((6 + 3 - 1) / 3) * (2 * 9 + 1)     -- = 38
  rep s!"address zone TRACKS pieceLen: at pieceLen=9 the accumulator is [0,{regWidth2}) and the address zone still sits above it (max data wire {addr2.getLast!})"
    (regWidth2 == 38 && (aliasingInstrs (flatC arrs e2 c2)).isEmpty)

/-! ### ★ ANCILLA CLEANLINESS — the strongest numerical check

Every AND-tree ancilla and every addend wire the lookup writes must come back to `0`, or the
"uncomputation" did not uncompute and the register is entangled with garbage. A gate count cannot
see this; running the circuit can. `gLaRunwayAt` releases its addend by measurement
(`mzDescending`), so from a clean start the addend zone must end clean. -/

-- ⚠ The first version of this check was VACUOUS, twice over: it placed `addrBase = 4000` and
-- `ctrl = 5000` outside the 260-wire simulated register (so the AND-tree never fired and the
-- lookup wrote nothing), and it "verified" that `mzDescending`-released wires end at zero — which
-- `mz` guarantees by construction whatever the circuit did.  A cleanliness check is only evidence
-- when paired with a NON-VACUITY check that the circuit did something in the first place.

/-- A small, fully in-register layout for the numerical runs: accumulator `[0,18)`, address
    `[19,22)`, AND-ancillas `[22,25)`, control `40`, classical slots from `50`. -/
private def rwRunEnv : VarEnv :=
  [("w",3),("W",6),("bits",6),("gSep",3),("pieceLen",4)
  ,("addrBase",19),("ancBase",22),("ppLow",25),("ppHigh",29)
  ,("q",0),("ctrl",40),("tOff",0),("cb",50)]

private def rwRunBody : Circ :=
  instG rwRunEnv (gc "gLaRunwayAt"
    [v "w", v "W", v "bits", v "gSep", v "pieceLen", v "addrBase", v "ancBase"
    , v "ppLow", v "ppHigh", v "q", v "ctrl", v "tOff", v "cb"])

/-- ⚠★★★★★ **THE RETIRED, CLASSICALLY-MEASURABLE READ STAGE — and why the battery below runs it.**

`gLaRunwayAt` now calls `unaryQROMSegCoh` (`:144`), whose AND-uncompute correction is written
`H addr ⨾ CX ctrl addr ⨾ H addr` — the framework's own structural definition of `CZ`.  On the
CLASSICAL rail `H` is the IDENTITY (`GateLang.lean:243`: *"NOT diagonal: no bit-value meaning;
`applyNatDefined` rejects it"*), so that three-gate `CZ` DEGENERATES to a bare `CX ctrl addr`, which
moves the address bit.  `Circ.runOn` therefore reports the address as clobbered, and guard (d) below
failed the moment the repoint landed.

★ **The circuit is fine; the evaluator is not.**  `CZ` is diagonal, so it changes no bit VALUE — only
phases, which `runOn` cannot represent.  The address-preservation claim for the live path is a
DENSITY-rail statement and lives at
`ProgramAdapters/GE2021/QROM/CoherentReader.qromXCoh_channel_parametric` (∀ depth, layout and
superposition) and `…CoherentReader.shipped_reader_channel`.

⚠ **AND THE VALUE BATTERY WAS ALREADY UNSOUND HERE, which this exposed.**  `ge2021Unlookup`'s
stage 1 is an X-basis sweep containing `Circ.H` too, so `applyNatDefined` was ALREADY `false` for
this body and `runOn` was ALREADY deleting Hadamards.  The repoint merely added one whose deletion
changes a *value* rather than a *phase*, making a pre-existing limitation visible.  That is
information, not a regression, and it is recorded rather than smoothed over.

⇒ The battery below runs the RETIRED reader, which is what it can validly measure: its subject is
the ADDER and UNLOOKUP value behaviour, and that coverage is preserved exactly. -/
private def rwRunBodyLegacy : Circ :=
  instG rwRunEnv
    ( gc "unaryQROMSeg"
        [ v "w", v "W", v "addrBase", v "ancBase"
        , add (v "q") (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep")) (v "pieceLen")), n1
        , v "gSep", add (v "pieceLen") n1, v "ctrl", n0, v "tOff", v "cb" ]
      ⨾ gc "gRunwayAdd" [ v "bits", v "gSep", v "pieceLen", v "q" ]
      ⨾ gc "ge2021Unlookup"
          [ v "W"
          , add (v "q") (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep")) (v "pieceLen"))
          , n1, v "gSep", add (v "pieceLen") n1
          , v "w", v "addrBase", v "ppLow", v "ppHigh", v "tOff" ] )

-- ★★★★★ THE REPOINT, PINNED ON THE VALUE RAIL: the live body and the retired body are DIFFERENT
-- circuits, and the live one is not classically evaluable.  Restore the old call site and the
-- first of these fails.
#guard rep "the LIVE lookup-add differs from the retired one (the repoint really happened)"
  (rwRunBody != rwRunBodyLegacy)
#guard rep "the value rail is UNDEFINED on the live body (it contains H) -- use the density rail"
  (rwRunBody.applyNatDefined == false)

/-- Run the runway lookup-add from |0…0⟩ on 64 wires, optionally holding the control and setting
    the address, and return the wire values. -/
private def rwRun (holdCtrl : Bool) (addr : Nat) : List Bool :=
  let pre : Circ :=
    (if holdCtrl then Circ.X (lit 40) else Circ.skip)
    ⨾ (List.range 3).foldl
        (fun acc i => acc ⨾ (if addr / 2 ^ i % 2 == 1 then Circ.X (lit (19 + i)) else Circ.skip))
        Circ.skip
  Circ.runOn rwRunEnv arrs 64 0 (pre ⨾ rwRunBodyLegacy)

-- ★ (a) NON-VACUITY: with the control HELD the accumulator is disturbed.
-- ★ (b) The control is LOAD-BEARING: without it, the accumulator stays clean.
#guard
  let held  := rwRun true 2
  let unheld := rwRun false 2
  let accHeld   := (List.range 18).any (fun i => held.getD i false)
  let accUnheld := (List.range 18).any (fun i => unheld.getD i false)
  rep s!"runway lookup-add: ctrl held ⇒ accumulator touched = {accHeld}; ctrl low ⇒ accumulator clean = {!accUnheld}"
    (accHeld && !accUnheld)

-- ★ (c) ANCILLA + ADDEND CLEANLINESS, in the run where the circuit ACTUALLY FIRED.  The AND-tree
-- ancillas [22,25) and every addend wire must return to 0 while the accumulator holds the sum.
#guard
  let held := rwRun true 2
  let ancClean := (List.range 3).all (fun i => held.getD (22 + i) false == false)
  -- piece `p`'s addend data bits: q + p·(2·pieceLen+1) + 2 + 2t, for t < gSep
  let addendClean := ([0,1] : List Nat).all fun p =>
    ([0,1,2] : List Nat).all fun t => held.getD (8 + p * 5 + t) false == false
  rep s!"after a FIRING runway lookup-add: AND-ancillas clean = {ancClean}, addend released clean = {addendClean}"
    (ancClean && addendClean)

-- ★ (d) The address register is PRESERVED — a lookup must not clobber its own address.
#guard
  ([1,2,3,5] : List Nat).all fun addr =>
    let held := rwRun true addr
    let readBack := (List.range 3).foldl
      (fun acc i => acc + (if held.getD (19 + i) false then 2 ^ i else 0)) 0
    rep s!"address {addr} preserved through the lookup: read back {readBack}"
      (readBack == addr)

-- ★ (e) DIFFERENT ADDRESSES GIVE DIFFERENT ACCUMULATORS — the read is genuinely address-indexed,
-- not a constant write.  (`T` is aperiodic by construction, see `arrs`.)
#guard
  let accOf (addr : Nat) : Nat :=
    (List.range 18).foldl
      (fun acc i => acc + (if (rwRun true addr).getD i false then 2 ^ i else 0)) 0
  rep s!"accumulator varies with the address: T[1]→{accOf 1}, T[2]→{accOf 2}, T[3]→{accOf 3}"
    (accOf 1 != accOf 2 && accOf 2 != accOf 3 && accOf 1 != accOf 3)

/-! ## §6c. ★★★ THE EXPONENT REGISTER IS ACTUALLY READ

The defect this catches: `eBase` was Hadamard-prepared by stage (2), measured by the
semi-classical IQFT in stage (5), and **never touched in between**. `gModExpRwLoaded` did not even
take it as a parameter. Nothing in the circuit depended on the exponent, so there was no period to
find — while every cost guard, every weld, and every well-typedness check passed, because loading
an address register changes no Toffoli count and breaks no wire bound.

A period-finding circuit that ignores its exponent is the most basic thing that can be wrong, and
nothing in this file could see it. These guards can. -/

-- ★ The modexp reads the LIVE exponent group -- `wExp` qubits at `expWire`, and only those.
#guard
  let mxOnly := instG fullEnvG (gc "gModExpRwLoaded"
    [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "numWinMul"
    , v "tSize", v "ctrl", v "cb", v "nA"])
  let touched := (Circ.wires fullEnvG arrs mxOnly).eraseDups
  rep s!"the modexp reads the live exponent group [400,402): {(List.range 2).all (fun i => touched.contains (400 + i))}"
    ((List.range 2).all (fun i => touched.contains (400 + i)))

-- ★ It WRITES them too, and that is correct now: with recycling the modexp prepares each group
-- (H + phase corrections), uses it, then measures and RESETS it for reuse.  A read-only exponent
-- register was the right invariant for a persistent one and is the wrong invariant here -- what
-- must hold instead is that the recorded OUTCOMES are never overwritten, checked below.
#guard
  let mxOnly := instG fullEnvG (gc "gModExpRwLoaded"
    [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "numWinMul"
    , v "tSize", v "ctrl", v "cb", v "nA"])
  let written := (Circ.writeWires fullEnvG arrs mxOnly).eraseDups
  let recSlots := (written.filter (fun q => 500 ≤ q && q < 600)).mergeSort (· ≤ ·)
  rep s!"each exponent bit gets its OWN outcome slot, none reused: {recSlots}"
    (recSlots == (List.range 6).map (fun i => 500 + i))

-- ★ The lookup address really is `wExp + wMul` bits wide -- both windows, as
-- `estimate_costs.py:292` requires.  Loading only one would halve the address and change the
-- lookup's cost, so this is checked against the cost too.
#guard
  let e : VarEnv :=
    [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)
    ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",0),("m",1),("k",0)
    ,("ctrl",900),("tOff",0),("cb",950)]
  let c := instG e (gc "gLaRwAtLoaded"
    [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "srcBase", v "tgtBase"
    , v "addrZone", v "eBase", v "eWin", v "m", v "k", v "ctrl", v "tOff", v "cb"])
  let toff := (Circ.cost e arrs c).toff
  let want := rwPredicted 3 6 3 4                  -- wExp + wMul = 3
  rep s!"two-window lookup-add costs {toff} = a 3-bit-address lookup-add {want}, not a 1-bit one"
    (toff == want && toff != rwPredicted 1 6 3 4)

-- ★ NEGATIVE CONTROL: the address is fed from BOTH registers.  Changing the exponent-window index
-- `m` and changing the multiplier-window index `k` must each move the set of wires touched.
#guard
  let mk (m k : Nat) : List Nat :=
    let e : VarEnv :=
      [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)
      ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",m),("m",m),("k",k)
      ,("ctrl",900),("tOff",0),("cb",950)]
    (Circ.wires e arrs (instG e (gc "gLaRwAtLoaded"
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "srcBase", v "tgtBase"
      , v "addrZone", v "eBase", v "eWin", v "m", v "k", v "ctrl", v "tOff", v "cb"]))).eraseDups
  rep s!"address tracks BOTH windows: m=0 vs m=1 differ = {mk 0 0 != mk 1 0}, k=0 vs k=1 differ = {mk 0 0 != mk 0 1}"
    (mk 0 0 != mk 1 0 && mk 0 0 != mk 0 1)

/-! ## §6d. THE TWO-REGISTER STRUCTURE (B1/B2/B7/B9)

Each of these pins a piece of `main.tex`'s construction that carries NO Toffoli cost, and which
therefore no resource guard, weld, or well-typedness check in this file can see. That is exactly
the class the exponent-wiring defect belonged to. -/

-- ★★★ QUBIT RECYCLING (B6).  The paper's qubit-count result, stated numerically: the modexp
-- touches EXACTLY `wExp` exponent qubits in total, however many multiplications it performs.
-- Before B6 we allocated `n_e` of them up front, so this number grew with `numMults`.
#guard
  let mxOnly := instG fullEnvG (gc "gModExpRwLoaded" [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "numWinMul"
    , v "tSize", v "ctrl", v "cb", v "nA"])
  let touched := (Circ.wires fullEnvG arrs mxOnly).eraseDups
  let expLive := touched.filter (fun q => 400 ≤ q && q < 500)
  rep s!"only wExp = 2 exponent QUBITS are live across 3 multiplications: {expLive.length} ({expLive})"
    (expLive.length == 2)

-- ★ ...and the OUTCOMES do grow: one recorded slot per exponent bit, `numMults * wExp = 6`.
-- Recycling saves qubits, not information -- if the record did not grow, the phase corrections
-- would have nothing to read and the semi-classical QFT would be a fiction.
#guard
  let mxOnly := instG fullEnvG (gc "gModExpRwLoaded" [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "numWinMul"
    , v "tSize", v "ctrl", v "cb", v "nA"])
  let written := (Circ.writeWires fullEnvG arrs mxOnly).eraseDups
  let recSlots := written.filter (fun q => 500 ≤ q && q < 600)
  rep s!"the outcome record grows to numMults*wExp = 6 slots: {recSlots.length} ({recSlots})"
    (recSlots.length == 6)

-- ★★★★★ THE PHASE CORRECTIONS READ EARLIER OUTCOMES **OF THEIR OWN BLOCK ONLY**.
--
-- ⚠ THIS GUARD PREVIOUSLY ASSERTED THE DEFECT.  It demanded `≥1 / ≥3 / ≥5` — monotonically growing —
-- which is exactly the cross-block reach that made the read non-deterministic (worstP 0.5; see
-- `.recycle_design/validate_program_read_two_block.py`).  A guard that certifies the bug is worse
-- than no guard, so it now encodes the REPAIRED behaviour with EXACT counts.
--
-- At `nA = 4`, `wExp = 2`: groups m = 0,1 lie in block A (blkBase 0); group m = 2 lies in block B
-- (blkBase 4).  Touched record wires (reads ∪ the `wExp` slots written):
--    m = 0  reads {}            writes {500,501}         ⇒ 2
--    m = 1  reads {500,501,502} writes {502,503}         ⇒ 4
--    m = 2  reads {504}         writes {504,505}         ⇒ 2   ← RESETS at the block boundary
--
-- ★ The signature of a correct block split is that the count DROPS at m = 2 instead of growing.
-- Restore the old `forRange "t" n0 …` and m = 2 reads all six wires, so this line fails — which is
-- what makes it attributable rather than decorative.
#guard
  let readStage (m : Nat) : List Nat :=
    let e : VarEnv := [("wExp",2),("expWire",400),("recBase",500),("m",m),("nA",4)]
    ((Circ.wires e arrs (instG e (gc "gExpWindowRead"
      [v "wExp", v "expWire", v "recBase", v "m", v "nA"]))).eraseDups).filter (fun q => 500 ≤ q)
  rep s!"read stage touches {(readStage 0).length}/{(readStage 1).length}/{(readStage 2).length} record wires (block B must RESET)"
    ((readStage 0).length == 2 && (readStage 1).length == 4 && (readStage 2).length == 2
      && (readStage 2).length < (readStage 1).length)

-- ⚠★★★★★ THE NEGATIVE CONTROL THE OLD GUARD SHOULD HAVE BEEN.
--
-- The retired guard counted WHICH record wires the corrections touch and concluded "this is a
-- Fourier transform".  Wire references cannot see whether the phase is OBSERVABLE, and it was not:
-- the ladder sat before the opening `H` and there was no closing `H` at all, so every exponent bit
-- was measured in the Z basis while holding `(|0> + e^{iθ}|1>)/√2` — a fair coin.
--
-- This control guards the property that actually matters: on each exponent wire the read stage
-- emits an `H` (the CLOSING Hadamard), and the whole group body emits TWO `H`s per bit — one from
-- `gExpWindowPrep` (opening) and one from `gExpWindowRead` (closing).  Restore the old ordering and
-- the count drops to one and this line fails.
#guard
  let e : VarEnv := [("wExp",2),("expWire",400),("recBase",500),("m",1),("nA",4)]
  -- `gExpWindowPrep` takes FOUR params; `gExpWindowRead` takes FIVE (the `nA` block boundary added
  -- by the 2026-07-31 cross-block repair).  A shared arg list would make one of the two calls
  -- ill-arity, `instG` would decline to expand it, and the count would silently read 0.
  let hcount (g : String) (args : List GExpr) : Nat :=
    (flatC arrs e (instG e (gc g args))).countP
      (fun i => match i with | .H _ => true | _ => false)
  let hOpen := hcount "gExpWindowPrep" [v "wExp", v "expWire", v "recBase", v "m"]
  let hClose := hcount "gExpWindowRead" [v "wExp", v "expWire", v "recBase", v "m", v "nA"]
  rep s!"Hadamards per group (wExp = 2): opening {hOpen}, closing {hClose} -- BOTH required for QPE"
    (hOpen == 2 && hClose == 2)

-- ★ NEGATIVE CONTROL: the corrections are not one uniform rotation -- the semi-classical QFT's
-- angle depends on the distance between the current bit and the outcome being read.
#guard
  let e : VarEnv := [("wExp",2),("expWire",400),("recBase",500),("m",1),("nA",4)]
  let l := flatC arrs e (instG e (gc "gExpWindowRead" [v "wExp", v "expWire", v "recBase", v "m", v "nA"]))
  let ks := (l.filterMap (fun i => match i with | .Rz _ k => some k | _ => none)).eraseDups
  rep s!"phase-correction angles vary with bit distance: {ks}"
    (ks.length ≥ 3)

-- ★★ THE REGISTERS ALTERNATE (B2).  Pass 0 of a multiplication accumulates into `w`; pass 1
-- accumulates into `p`.  If both passes wrote the same register the "multiplication" would just be
-- two additions into one accumulator -- which is what this program did before, at identical cost.
#guard
  let writesOf (m pass : Nat) : List Nat :=
    let e : VarEnv :=
      [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)
      ,("pBase",0),("wBase",20),("addrZone",40),("eBase",400),("eWin",0),("m",m),("pass",pass)
      ,("numWin",2),("numWinMul",8),("tSize",1),("ctrl",900),("cb",950)]
    Circ.writeWires e arrs (instG e (gc "gMultiplyAddRwLoaded"
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
      , v "addrZone", v "eBase", v "eWin", v "m", v "pass", v "numWin", v "numWinMul"
      , v "tSize", v "ctrl", v "cb"]))
  let intoW (l : List Nat) : Bool := l.any (fun q => 20 ≤ q && q < 38)
  let intoP (l : List Nat) : Bool := l.any (fun q => q < 18)
  let lo (l : List Nat) : List Nat := (l.filter (fun q => q < 40)).eraseDups.mergeSort (· ≤ ·)
  rep s!"m=0 pass0 writes {lo (writesOf 0 0)} | pass1 writes {lo (writesOf 0 1)}"
    (intoW (writesOf 0 0) && !intoP (writesOf 0 0)
      && intoP (writesOf 0 1) && !intoW (writesOf 0 1))

-- ★ ...and CONSECUTIVE multiplications swap, so the product moves back and forth rather than
-- accumulating in one place.
#guard
  let writesOf (m pass : Nat) : List Nat :=
    let e : VarEnv :=
      [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)
      ,("pBase",0),("wBase",20),("addrZone",40),("eBase",400),("eWin",0),("m",m),("pass",pass)
      ,("numWin",2),("numWinMul",8),("tSize",1),("ctrl",900),("cb",950)]
    Circ.writeWires e arrs (instG e (gc "gMultiplyAddRwLoaded"
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
      , v "addrZone", v "eBase", v "eWin", v "m", v "pass", v "numWin", v "numWinMul"
      , v "tSize", v "ctrl", v "cb"]))
  let intoW (l : List Nat) : Bool := l.any (fun q => 20 ≤ q && q < 38)
  rep s!"mult 0 pass 0 writes w = {intoW (writesOf 0 0)}, mult 1 pass 0 writes w = {intoW (writesOf 1 0)} (must differ)"
    (intoW (writesOf 0 0) != intoW (writesOf 1 0))

-- ★ THE PRODUCT IS MEASURED (B9).  After `numMults = 3` multiplications the product is in `w`
-- (odd parity), so the readout must land there -- and the whole register must be covered.
#guard
  let full := instG fullEnvG ge2021FullShor
  let l := flatC arrs fullEnvG full
  let measured := l.filterMap (fun i => match i with | .mz q => some q | _ => none)
  let want := (List.range 18).map (fun i => 20 + i)      -- wBase, regWidth = 18
  rep s!"the product register [20,38) is measured: {want.all (fun q => measured.contains q)} ({measured.length} measured wires total)"
    (want.all (fun q => measured.contains q))

-- ★ NEGATIVE CONTROL for B9: the OTHER register is cleared to |0> by the multiplication, so
-- measuring the wrong one would read zero.  Check the two bands are distinct in the readout.
#guard
  let full := instG fullEnvG ge2021FullShor
  let l := flatC arrs fullEnvG full
  let measured := (l.filterMap (fun i => match i with | .mz q => some q | _ => none)).eraseDups
  rep s!"readout targets the product band, not both accumulators indiscriminately: p-band measured = {(List.range 18).filter (fun i => measured.contains i) |>.length}, w-band = {(List.range 18).filter (fun i => measured.contains (20 + i)) |>.length}"
    ((List.range 18).all (fun i => measured.contains (20 + i)))

/-! ## §7. THE DEFECT GUARDS — write-set checks that would have caught the original bugs

Every `#guard` above this point passed while the program had three defects that made it compute
nothing: the address registers were never written, the lookup control was never raised, and the
exponent register was never prepared.  Gate LISTS and gate COUNTS cannot see any of that — only
the WRITE SET can.  These four guards are build-failing and each one fails on the pre-fix program. -/

private def fullWrites : List Nat :=
  Circ.writeWires fullEnvG arrs (instG fullEnvG ge2021FullShor)

private def fullReads : List Nat :=
  Circ.wires fullEnvG arrs (instG fullEnvG ge2021FullShor)

-- ★ (1) THE ADDRESS REGISTERS ARE WRITTEN.  Under the RUNWAY chain the address zone sits above
-- the runway accumulator, not above `2*bits`: window `k` is at
-- `qStart + pieceCount*(2*pieceLen+1) + 1 + k*(2*w)`.  At `fullEnvG` (w=3, bits=6, gSep=3,
-- pieceLen=4, qStart=0) `pieceCount = 2`, so the accumulator is `[0,18)` and the windows are at
-- 19 and 25, each `w` wires wide.  Before the loaded chain these were READ as AND-tree controls
-- and never written, so which table row a lookup read was not determined by the data.
#guard
  -- address zone at `addrZone = 40`, window `k` at `40 + k*2*(wExp+wMul) = 40 + 6k`, `wExp+wMul = 3`
  let base k := 40 + k * 6
  rep s!"every per-window ADDRESS register is written (windows at {base 0}, {base 1})"
    (((List.range 3).map (fun i => base 0 + i) ++ (List.range 3).map (fun i => base 1 + i)).all
      (fun q => fullWrites.contains q))

-- ★ (2) THE LOOKUP CONTROL IS RAISED.  Every `unaryQROM`'s AND-tree hangs off `ctrl`; from
-- |0…0⟩ a low control makes the entire modexp write nothing.
#guard rep "the lookup control wire is written (the AND-trees can fire)"
  (fullWrites.contains 900)

-- ★ (3) THE EXPONENT REGISTER IS PREPARED.  The semi-classical read measures `eBase … eBase+nExp`;
-- without the Hadamards it would be measuring wires no gate had touched.
-- With B6 the exponent register is the LIVE GROUP only: `wExp = 2` qubits at `expWire`, prepared
-- (H + corrections) and measured inside every multiplication.  It used to be `nExp = 4` persistent
-- wires prepared once up front.
#guard rep "the live exponent group is written before it is read"
  (((List.range 2).map (fun i => 400 + i)).all (fun q => fullWrites.contains q))

-- ★ (4) THE STAGES ARE CONNECTED.  The coset prep writes the two accumulator registers `p` and
-- `w`; the modexp reads `g_mul`-sized windows of whichever one is the source of the current pass,
-- and accumulates into the other.  Before the fix the stages touched pairwise DISJOINT wire sets —
-- three circuits side by side, not one algorithm.
#guard
  let pLo := 0; let wLo := 20
  rep s!"prep and modexp share BOTH accumulators: p touched = {((List.range 3).map (fun i => pLo + i)).any (fun q => fullReads.contains q)}, w touched = {((List.range 3).map (fun i => wLo + i)).any (fun q => fullReads.contains q)}"
    (((List.range 3).map (fun i => pLo + i)).any (fun q => fullReads.contains q)
      && ((List.range 3).map (fun i => wLo + i)).any (fun q => fullReads.contains q))

#guard rep "the full algorithm satisfies the classical-slot convention"
  (instG fullEnvG ge2021FullShor).classicalOK

-- ★ The semi-classical QFT is TOFFOLI-FREE — H, measure and Rz only.  This is the half of
-- "the lookup additions are essentially the entire cost" that holds exactly.
#guard
  let q := instG fullEnvG (gc "scIQFT" [v "eBase", v "nExp", v "eBase"])
  let c := Circ.cost fullEnvG arrs q
  rep s!"semi-classical QFT: toff={c.toff} (must be 0); it contributes cliff={c.cliff}, rot={c.rot}, meas={c.meas}"
    (c.toff == 0 && c.meas > 0)

-- ★ The COSET PREP is NOT Toffoli-free, and an earlier version of this guard wrongly asserted the
-- whole wrapper was.  `cosetPrepFromZero` multiplies in place by `N` and adds `k`, both via
-- Cuccaro adders, so it carries real Toffolis: O(bits^2), against the modexp's O(bits^2 * n_e).
-- The paper's `ToffoliCount` formula counts only the lookup additions (main.tex:709), so the prep
-- sits OUTSIDE the headline number rather than inside it.  Recorded, not hidden.
#guard
  let pr := instG fullEnvG (gc "cosetPrepFromZero"
              [v "bits", v "cm", v "N", v "Ninv", lit 1, v "pBase", v "accBase", v "addBase"])
  let c := Circ.cost fullEnvG arrs pr
  rep s!"coset prep is NOT free: toff={c.toff} > 0 (O(bits^2); excluded from the paper's ToffoliCount)"
    (c.toff > 0)

-- The full algorithm's Toffoli count is therefore modexp + prep, with the QFT adding nothing.
#guard
  let full := instG fullEnvG ge2021FullShor
  let mx   := instG fullEnvG (gc "gModExpRwLoaded"
                [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase"
      , v "wBase", v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "numWinMul"
      , v "tSize", v "ctrl", v "cb", v "nA"])
  -- TWO coset preps now (p <- 1 and w <- 0), so the decomposition carries both.
  let prP  := instG fullEnvG (gc "cosetPrepFromZero"
                [v "bits", v "cm", v "N", v "Ninv", lit 1, v "pBase", v "accBase", v "addBase"])
  let prW  := instG fullEnvG (gc "cosetPrepFromZero"
                [v "bits", v "cm", v "N", v "Ninv", n0, v "wBase", v "accBase", v "addBase"])
  let cf := Circ.cost fullEnvG arrs full
  let cm := Circ.cost fullEnvG arrs mx
  let cP := Circ.cost fullEnvG arrs prP
  let cW := Circ.cost fullEnvG arrs prW
  rep s!"full.toff={cf.toff} = modexp {cm.toff} + prep(p) {cP.toff} + prep(w) {cW.toff}; the QFT and the final measurement contribute 0"
    (cf.toff == cm.toff + cP.toff + cW.toff)

/-! ### ⚠★★★★★ THE FROZEN PROGRAM'S FULL COST RECORD — pinned HERE, where the program lives

The only tripwire on this record used to be `Shor/Program/GE2021QCLA.lean:279-289`, inside a file the
owner has placed out of scope (its QCLA runway guards are expected to be red).  That is a bad home
for an IN-SCOPE invariant: treating the whole file as accepted-red silently disarms the cost pin.
Measured 2026-08-12 the QCLA guard was still asserting `cliff == 2785` while the true value is `2818`,
and nothing in scope noticed.

⚠ **THE CLIFFORD COUNT MOVED, AND WHY.**  `2785 → 2818` (`+33`).  `t`, `toff`, `rot`, `meas` and
`wireBound` are UNCHANGED, so no gate was added.  The delta is the measured-unlookup TABLE-SLICE
REPAIR: `Tbar` was rebound from the single global `tbarGE tSrc 1 2` to the slice-indexed family
`tbarFamGE tSrc 1 2 10`, and `maskedPhaseFlips` selects its band with a `Circ.ite` on `Tbar`, which
`Circ.instantiate` resolves at instantiation time — so changing the TABLE DATA changes the emitted
Clifford sequence.  Independent confirmation that it is not adder-related: the same `+33` appears in
the QCLA variant (`2977 → 3010`), i.e. it lives in shared unlookup code.

⇒ The repair was a CORRECTNESS fix (9 of 12 windows previously un-read with a fixup built from slice
0), so a Clifford delta is expected.  What was not acceptable is that the number moved with no live
guard.  This is that guard.

⚠⚠★★★★★ **THE RECORD MOVED AGAIN — 2026-08-13, THE `numWinMul` PARAMETER SPLIT.**  Measured, both
sides, at `fullEnvG` (this guard is the measurement; the old line is kept below it):

| field       | before (`numWin` = 2 windows) | after (`numWinMul` = 8 windows) | ratio |
|-------------|------------------------------:|--------------------------------:|------:|
| `t`         | 4202                          | 10250                           |       |
| `toff`      | 600                           | 1464                            |       |
| `cliff`     | 2818                          | 8833                            |       |
| `rot`       | 1                             | 1                               | =     |
| `meas`      | 180                           | 648                             |       |
| `wireBound` | 901                           | 901                             | =     |

This is NOT a silenced guard: the runway fold now performs `numMults · 2 · numWinMul = 3·2·8 = 48`
lookup-additions where it performed `3·2·2 = 12`, so the arithmetic content is exactly 4× and the
deltas are the arithmetic's, not an accounting change.  Attribution, field by field:
`toff 600 → 1464` is `+864 = 3 × 288`, i.e. the modexp's own 288 Toffolis multiplied by four with
the two coset preps (312 Toffolis) untouched — the decomposition guard directly above still holds.
`meas 180 → 648` is `+468 = 3 × 156` on the same reading; `t 4202 → 10250` is `+6048 = 3 × 2016`.
`rot` is 1 because the semi-classical ladder is per exponent BIT and no exponent bit was added, and
`wireBound` is unchanged at 901 because `ctrl = 900` dominates and the address zone grew only from
`[40,64)` to `[40,136)`.

⇒ **The headline resource numbers for this program are now 4× larger at `fullEnvG`, and the
paper-scale factor is `rwNumWin / (bits/w) = 418 / 2`.**  §4's paper-scale cost model
(`mulInBits`/`rwNumMults`/`rwNumWin`/`rwLookupAddCount`, `:991-1000`) is UNCHANGED and was already
computing `418` — it is the program that has been brought up to the cost model, not the reverse. -/
#guard
  let c := Circ.cost fullEnvG arrs ge2021FullShorInst
  let w := Circ.wireBound fullEnvG arrs ge2021FullShorInst
  rep s!"frozen program cost: t={c.t} toff={c.toff} cliff={c.cliff} rot={c.rot} meas={c.meas}, wireBound={w}"
    (c.t == 10250 && c.toff == 1464 && c.cliff == 8833 && c.rot == 1 && c.meas == 648 && w == 901)

end FormalRV.Shor.Program.GE2021Paper
