/-
# Gidney 2025 — the shared VOCABULARY

The gadgets and residue-arithmetic helpers `Gidney2025Direct` builds on. Extracted from the
retired `Gidney2025Full` so the faithful transcription does not depend on the module it replaced.

⚠ THIS FILE IS VOCABULARY, NOT STRUCTURE. Nothing here decides what the algorithm DOES — that
lives entirely in `Gidney2025Direct`, transcribed from `detailed_example_code.py`. The retired
module's defect was that its structure came from assembling pieces like these; keeping them
separate is what stops that recurring.
-/
import FormalRV.Shor.Program.Gidney2025Paper
import FormalRV.Shor.Program.Gidney2025Phaseup
import FormalRV.Shor.Program.Gidney2025Residue

namespace FormalRV.Shor.Program.Gidney2025Vocab

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open GExpr Circ

private def v (s : String) : GExpr := var s
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
private def n0 : GExpr := lit 0
private def n1 : GExpr := lit 1
private def n2 : GExpr := lit 2
private def n3 : GExpr := lit 3

/-! ## The gadget vocabulary -/

def vocabGadgets : GadgetEnv :=
  [ { name := "lookupPP", params := ["a","W","addrBase","ppBase","posBase","posStride","tOff"]
    , doc := "power-product lookup: 2^a - a - 1 Toffoli, measured X-basis release"
    , body := gc "powerProduct" [v "a", v "addrBase", v "ppBase"]
              -- ⚠★★★ THE OUTPUT-BIT BINDER IS `jOut`, NOT `j`, AND THAT IS LOAD-BEARING.
              -- `gLoop1` binds `j` for its window index and passes `tOff + j*2^w1` in as `tOff`.
              -- With this binder named `j`, `Circ.expand`'s textual substitution CAPTURES it: the
              -- row index becomes `Tanf[jOut*2^w1 + S]` instead of `Tanf[jOuter*2^w1 + S]`, i.e.
              -- the wrong table row, and the emitted control wire moves (30 vs 31 at the probe
              -- setting W1=2,w1=1,D=2).  `calleeSafe` rejected exactly this, and `gLoop1` was the
              -- ONLY unsafe gadget in the environment.  See `Direct/Release.lean` §6.
              ⨾ forRange "S" n0 (pow n2 (v "a"))
                  (forRange "jOut" n0 (v "W")
                    (Circ.ite (GPred.testBit (idx "Tanf" (add (v "tOff") (v "S"))) (v "jOut"))
                      (CX (add (v "ppBase") (v "S"))
                          (add (v "posBase") (mul (v "posStride") (v "jOut")))) Circ.skip))
              ⨾ gc "powerProductRelease" [v "a", v "addrBase", v "ppBase"] }

    -- ★★★★★ loop4, TRANSCRIBED (py's `loop4`, read verbatim):
    --
    --     trunc = conf.truncated_modulus
    --     for j in range(conf.num_windows4):
    --       Q_k = Q_residue[j*window4:][:window4]
    --       table = conf.lookup4[i, j].venting_into_new_table() ; table2 = trunc - table
    --       Q_acc -= table[Q_k]                                   # modular subtract
    --       Q_acc[:-1] += Q_acc[-1].ghz_lookup(trunc)             # gated add-back
    --       if Q_acc[-1].mx_rz():                                 ★ CLASSICAL branch on the
    --         qpu.z(Q_acc[:-1] >= table2[Q_k])                       measured wrap bit
    --       qpu.z(table.vent[Q_k])                                ★ vent phase lookup
    --
    -- ★ THE PAPER'S 2.5 ADDITIONS / 1.5 LOOKUPS PER WINDOW DECOMPOSES EXACTLY:
    --     2 additions   the modular subtract + gated add-back  (= `gidneyModAddRegMeas`)
    --     0.5 addition  the CONDITIONAL comparison
    --     1 lookup      `table[Q_k]`
    --     0.5 lookup    the CONDITIONAL `table2[Q_k]`
    -- The halves are a classically-conditioned BRANCH, not a per-pair amortization.
    -- ⚠ The retired `fL4Row` appended `⌈W4/2⌉` fixes AFTER all the windows. Both wrong: the fix is
    -- PER WINDOW and INTERLEAVED, and it is gated on that window's own measured wrap bit.
    -- ⚠ `Circ.costN?` charges a `cif` body UNCONDITIONALLY, so the 0.5-weighted terms are counted
    -- at full weight — this OVER-reports (1 + 1 lookups vs 1.5), the safe direction.
  , { name := "gidneyAddNoCarry", params := ["n","cb"]
    , doc := "mod-2^n measured Gidney adder, carry-out discarded: n-1 Toffoli (the paper's addCost)"
    , body :=
        gc "gidneyForwardProp" [sub (v "n") n1]
        ⨾ gc "finalCxCascade" [v "n"]
        ⨾ forRange "k" n0 (sub (v "n") n2)
            (gc "gidneyMeasInteriorRev" [sub (sub (v "n") n2) (v "k"), v "cb"])
        ⨾ gc "gidneyMeasFirstRev" [v "cb"] }

    -- `conditionalAddP` with the carry discarded. The add-back is mod `2^W` exactly as the
    -- subtract was, so the same reasoning applies; mirrored rather than edited in place because
    -- the repo's `conditionalAddP` is load-bearing for the GE2021 welds.
  , { name := "conditionalAddPNC", params := ["W","flag","p","cb"]
    , doc := "target += (flag ? p : 0), carry discarded: masked load ; no-carry adder ; unload"
    , body := gc "prepMaskedP" [v "W", v "p", v "flag"] ⨾ gc "gidneyAddNoCarry" [v "W", v "cb"]
                ⨾ gc "prepMaskedP" [v "W", v "p", v "flag"] }

    -- ★★★★★ E FIX — THE PAPER'S FREQUENCY-BASIS MEASUREMENT (main.tex:1598-1615, fig:qft-measure)
    --
    -- The old `scIQFT` was the textbook UNMERGED Griffiths-Niu ladder: `w(w-1)/2` classically
    -- controlled rotations, 671,104 phase gates at RSA-2048. main.tex:1598 says the opposite:
    --   "the deferred measurement principle can be used to merge the quadratically many controlled
    --    phase gates that normally appear in a QFT circuit into $n-1$ phase gates with adaptively
    --    determined phase angles"
    -- restated at :1615 as "the $n-1$ rotations done by the frequency basis measurement".
    --
    -- THE MERGE. In the unmerged ladder, measuring qubit `j` fires one rotation onto every
    -- still-live qubit `k < j`. But those rotations all COMMUTE and all act on the same qubit, so
    -- the ones destined for qubit `k` can be summed into a SINGLE angle, accumulated classically
    -- from the outcomes already in hand. Hence one rotation per qubit, `w-1` in total (the first
    -- qubit measured has nothing accumulated yet).
    --
    -- THE ANGLE IS NOT SYNTHESIZED. main.tex:1600/:1610: "If a classical constant $C$ is added
    -- into a $g$ qubit phase gradient state, controlled by a qubit $q$, then phase kickback will
    -- phase $q$ by $-C/2^g$ turns". So each of the `w-1` rotations is a CONTROLLED ADDITION of a
    -- classical constant into a shared gradient register — ordinary reversible arithmetic, using
    -- the adder this file already has. Gridsynth is invoked exactly ONCE ever, to prepare the
    -- gradient (main.tex:1659-1661), NOT once per rotation.
    --
    -- ⚠ WHAT IS MODELLED AND WHAT IS NOT. The constant is chosen at run time from the measurement
    -- record, which a static `ArrEnv` cannot express. The COST does not depend on which constant
    -- it is — a `g`-bit constant addition costs the same for every `C` — so the resource claim is
    -- exact while the adaptivity is represented by a table read. That is stated, not hidden.
    -- ★★★★★ X-BASIS MEASURE-AND-CLEAR — py's `mx_rz` / `del_measure_x`, main.tex:1289-1291
    -- verbatim: *"Measurement based uncomputations begin with a call to `qpu.mx_rz` or
    -- `qpu.del_measure_x`. For each qubit in the quint, these methods measure the qubit in the X
    -- BASIS then either clear the qubit to |0⟩ or deallocate it."*
    --
    -- `H q ⨾ Circ.mz q` IS that operation: `H` rotates the X basis onto the Z basis, `measure`
    -- reads it, and the outcome-conditioned `X` returns the wire to |0⟩. Exactly the shape
    -- `ge2021Unlookup` (GidneyPrograms.lean:574) and `powerProductRelease` (:318) already use.
    --
    -- ⚠ WHY IT MATTERS, and why a Z-basis `mzDescending` in this position is FATAL rather than
    -- cosmetic: after a lookup the output register is ENTANGLED with the address. Measuring it in
    -- the Z basis COLLAPSES THE ADDRESS — the same defect GidneyPrograms.lean:1768-1772 records
    -- for the GE2021 unlookup path. In the X basis the address survives and the only residue is a
    -- phase, which is what the vent (`phaseupPP`) is there to pay.
    --
    -- ⚠ INVISIBLE TO EVERY VALUE GUARD. `Circ.runAt` treats `H` as the identity, so `H ⨾ mz` and
    -- `mz` have the SAME bit-value semantics — no `runOn` check can tell them apart, and none of
    -- the 63 guards that predate this one could have. §6b guards the EMITTED GATES instead.
    -- ⚠ No `cb`: `Circ.mz q = measure q q ; cif q (X q)` derives the classical slot from the WIRE
    -- index, so there is no classical base to direct (the same reason `mzDescending`'s own `cb` is
    -- on MODE 4's allowlist — this gadget simply does not declare one).
  , { name := "mxDescending", params := ["W","base","stride"]
    , doc := "X-BASIS measure-and-clear of a register, back to front (py `mx_rz`/`del_measure_x`)"
    , body := forRange "k" n0 (v "W")
                ( H (add (v "base") (mul (v "stride") (sub (sub (v "W") n1) (v "k"))))
                  ⨾ Circ.mz (add (v "base")
                              (mul (v "stride") (sub (sub (v "W") n1) (v "k")))) ) }

  , { name := "gidneyModAddRegMeas", params := ["bits","p","cb"]
    , doc := "register-register measured modular adder (GidneyModAddReg.gidneyModAddRegMeasured)"
    , body :=
        -- ★ BOTH adds are mod `2^(bits+1)`: the subtract's carry-out is discarded (the UNDERFLOW
        -- indicator is the top VALUE bit at `3·bits+1`, read by the CX below — not the carry at
        -- `3·bits+2`), and the gated add-back is mod the same modulus. So both take `n-1`.
        gc "gidneyAddNoCarry" [add (v "bits") n1, v "cb"]
        -- ★★★★★ THE READ REGISTER HOLDS THE LOOKUP OUTPUT AT EVERY CALL SITE IN THE
        -- TRANSCRIPTION (`gLoop3Step`, `gLoop4Step`, `gUnloop3Step` all write it with `lookupPP`
        -- immediately before), and it is ENTANGLED with the address. It must be released in the
        -- X BASIS. It CANNOT simply be dropped: `conditionalAddPNC` below re-loads this same band
        -- with `prepMaskedP`, which XORs — so an unreleased band would corrupt the add-back.
        -- ⚠ `gidneyModAddRegMeasKeep` (the WELD BASELINE, below) keeps the Z-basis release, because
        -- it is welded gate-for-gate to `GidneyModAddReg.gidneyModAddRegMeasured`, whose read
        -- register holds a CLASSICAL constant and for which Z-basis release is correct.
        ⨾ gc "mxDescending" [add (v "bits") n1, n0, n3]
        ⨾ CX (add (mul n3 (v "bits")) n1) (add (mul n3 (add (v "bits") n1)) n2)
        ⨾ gc "conditionalAddPNC"
             [ add (v "bits") n1, add (mul n3 (add (v "bits") n1)) n2, v "p", v "cb" ]
        -- ★★★★★ THE WRAP BIT IS ALSO AN `mx_rz`. py:201 `phase_wrap = Q_helper[-1].mx_rz()`,
        -- py:242 `if Q_acc[-1].mx_rz():`, py:288 and py:314 — four sites, all X-BASIS, and all
        -- transcribed here as this single closing release of the flag that carries the wrap bit.
        -- It was Z-basis, which is the collapse-inducing form: the flag is a copy of the top VALUE
        -- bit and is therefore entangled with the register and the address.
        -- ★ AND IT IS WHAT MAKES §7's EXPECTED-COST HALVING LEGITIMATE. main.tex:1125 charges the
        -- conditional lookup+comparison at ½ "because the conditionals are `if Q_acc[-1].mx_rz():`
        -- — an X-BASIS MEASUREMENT outcome, uniformly random". A Z-basis measurement of the wrap
        -- bit is a deterministic function of the data, so the ½ weighting had no basis in the
        -- circuit that was actually emitted. Now it does.
        ⨾ H (add (mul n3 (add (v "bits") n1)) n2)
        ⨾ Circ.mz (add (mul n3 (add (v "bits") n1)) n2) }

    -- ★★★★★★ py:201 `phase_wrap = Q_helper[-1].mx_rz()` FOLLOWED BY py:202's PUSH.  The outcome must
    -- SURVIVE to py:305's pop, so it cannot go to `Circ.mz`'s WIRE-DERIVED slot `3(bits+1)+2`, which
    -- every later embedded adder overwrites (`gUnloop3` rewrites it once per step — §6/P6b).
    -- ★ THE RECORD COSTS ZERO QUBITS.  `St` has two DISJOINT arrays `q` and `c`
    -- (`GateLang.lean:855-858`), and `.measure q c` takes an INDEPENDENT classical index, which
    -- `runAt` does NOT shift through `embed` (`:883-885`) — so `rslot` is ABSOLUTE even though this
    -- gadget runs under `embed helpBase`.  The paper's `phase_wrap` is itself a classical `int`
    -- (`main.tex:1291`), so a classical-slot record is the FAITHFUL representation; a qubit record
    -- band would over-provision.
    -- ⚠ THE P6 REGISTER PRICED THIS AS "a LAYOUT change" by reading "record slot" as a WIRE
    -- commitment.  It is not: no wire is added and no existing base moves.
    -- ★ The conditional `X` still resets the wire, exactly as `Circ.mz` does, so the flag is |0⟩
    -- afterwards and remains free scratch for `gUnloop3Step`'s XOR.
  , { name := "gidneyModAddBackRec", params := ["bits","p","rslot","cb"]
    , doc := "gidneyModAddBack, recording the wrap bit's X-basis outcome to the ABSOLUTE slot `rslot`"
    , body :=
        CX (add (mul n3 (v "bits")) n1) (add (mul n3 (add (v "bits") n1)) n2)
        ⨾ gc "conditionalAddPNC"
             [ add (v "bits") n1, add (mul n3 (add (v "bits") n1)) n2, v "p", v "cb" ]
        ⨾ H (add (mul n3 (add (v "bits") n1)) n2)
        ⨾ Circ.measure (add (mul n3 (add (v "bits") n1)) n2) (v "rslot")
        ⨾ Circ.cif (v "rslot") (Circ.X (add (mul n3 (add (v "bits") n1)) n2)) }

    -- loop3's window step, PAPER-FAITHFUL: one biased lookup + the keystone modular adder.
    -- This is `tbl:subroutine-tallies`' loop3-body row exactly — 1 lookup, 2 additions.
    -- ★ THE CARRY-KEEPING MIRROR, kept SOLELY so the transcription can be welded. This is what
    -- `gidneyModAddRegMeas` was before the carry-discarding swap, and it is
    -- `GidneyModAddReg.gidneyModAddRegMeasured` term for term. The shipped gadget differs from it
    -- by exactly the dropped `gidneyLast` / `gidneyMeasLastRev` pair per addition — pinned below,
    -- so the optimization is measured against a welded baseline rather than asserted.
    -- ★★★★★ THE KEYSTONE, SPLIT — so the lookup-output release lands on ABSOLUTE classical slots.
    --
    -- `Circ.embed o b` shifts QUBIT indices by `o` but NOT classical slots (`Circ.runAt`,
    -- GateLang.lean:883-888). So a `Circ.mz` inside `embed base (...)` writes slot `q`, not
    -- `base + q` — every embedded adder writes the low slots `0, 3, 6, …` no matter where it sits.
    -- That is harmless for a release whose outcome is consumed immediately, and FATAL for one whose
    -- outcome must survive: py DEFERS the lookup's phase correction (py:202
    -- `push_uncompute_info((phase_wrap, table.vent))`) and pays it much later (py:321), by which
    -- time a dozen other embedded adders have overwritten slots 0,3,6,…
    --
    -- ★ THE FIX IS TO HOIST THE RELEASE OUT OF THE `embed`: the caller runs
    --      embed base (gidneyModAddSub) ; mxDescending [bits+1, base, 3] ; embed base (gidneyModAddBack)
    -- so the outcome of output wire `k` lands in slot `base + 3k` and the vent can read it.
    -- Toffoli is unchanged (the split is exactly where the release already was), so §7's cost pins
    -- and the `+2` weld comparison against `gidneyModAddRegMeasKeep` are untouched.
  , { name := "gidneyModAddSub", params := ["bits","cb"]
    , doc := "keystone, FIRST half: the mod-2^(bits+1) subtract. The caller releases the read band."
    , body := gc "gidneyAddNoCarry" [add (v "bits") n1, v "cb"] }

  , { name := "gidneyModAddBack", params := ["bits","p","cb"]
    , doc := "keystone, SECOND half: copy the wrap bit ; gated add-back ; X-basis release of the flag"
    , body :=
        CX (add (mul n3 (v "bits")) n1) (add (mul n3 (add (v "bits") n1)) n2)
        ⨾ gc "conditionalAddPNC"
             [ add (v "bits") n1, add (mul n3 (add (v "bits") n1)) n2, v "p", v "cb" ]
        -- the wrap bit is py's `mx_rz` (py:201/242/288/314) — X-basis, see `mxDescending`
        ⨾ H (add (mul n3 (add (v "bits") n1)) n2)
        ⨾ Circ.mz (add (mul n3 (add (v "bits") n1)) n2) }

    -- ★★★★★ THE VENT, main.tex:1465-1487 + Gidney2019 1905.07682:200-209.
    -- X-basis measuring a lookup output with outcome mask `m` leaves phase
    -- `(-1)^popcount(m &&& tab a)` on address `a`. That is XOR-LINEAR in `m`, so the correction is
    -- `W` STATIC phaseups — column `b` of the table — each applied under its own measured outcome
    -- bit. ⚠ VALIDATED ON A STATEVECTOR FIRST: residual phase 0 over all 840 (outcome, address)
    -- pairs at every (address width, W) tried.
    -- ★ The power products are computed ONCE and released ONCE, with the `W` conditioned
    -- masked-flip layers in between — the same shape as `ge2021Unlookup` (GidneyPrograms.lean:574)
    -- and the reason this costs the same Toffoli as a single `phaseupPP`.
  , { name := "ventPhaseup"
    , params := ["n","W","addrBase","ppLow","ppHigh","tOff","mBase","mStride"]
    , doc := "power products ONCE ; W outcome-conditioned masked-flip layers ; release ONCE"
    , body :=
        gc "powerProduct" [div (v "n") n2, v "addrBase", v "ppLow"]
        ⨾ gc "powerProduct" [sub (v "n") (div (v "n") n2)
                            , add (v "addrBase") (div (v "n") n2), v "ppHigh"]
        ⨾ forRange "b" n0 (v "W")
            (Circ.cif (add (v "mBase") (mul (v "mStride") (v "b")))
              (gc "maskedPhaseFlips"
                [ div (v "n") n2, sub (v "n") (div (v "n") n2), v "ppLow", v "ppHigh"
                , add (v "tOff") (mul (v "b") (pow n2 (div (v "n") n2))) ]))
        ⨾ gc "powerProductRelease" [div (v "n") n2, v "addrBase", v "ppLow"]
        ⨾ gc "powerProductRelease" [sub (v "n") (div (v "n") n2)
                                   , add (v "addrBase") (div (v "n") n2), v "ppHigh"] }

  , { name := "gidneyCompareRaw", params := ["n","cb"]
    , doc := "compare on the stride-3 frame: carry sweep ; copy top carry to flag ; measured reverse"
      -- ⚠ THE FULL forward sweep, not `gidneyForwardProp (n-1)`. The carry-OUT of an n-bit add is
      -- produced by position `n-1`, which only `gidneyLast` computes; `forwardProp (n-1)` stops at
      -- the carry INTO that position. Reading the wrong one made the flag wrong at 64 of 256 pairs
      -- (n = 4) — all of them sums that carry into the top bit without carrying out of it.
      -- ★ So a comparison costs `n`, one more than a mod-`2^n` addition's `n-1`. The paper charges
      -- comparisons as additions (main.tex:994); this is the honest, slightly-over direction.
    , body := gc "gidneyForward" [v "n"]
              ⨾ CX (add (mul n3 (sub (v "n") n1)) n2) (add (mul n3 (v "n")) n2)
              ⨾ gc "gidneyMeasReverse" [v "n", v "cb"] }
    -- ★★★★★ py's CONDITIONAL COMPARISON IS A PHASE FLIP, AND NO PHASE WAS BEING EMITTED.
    -- py:244  `qpu.z(Q_acc[:-1] >= table2[Q_k])`
    -- py:292  `qpu.z(Q_helper[:-1] < table1[Q_l])`      (and py:318, the same shape)
    -- and main.tex:1298 defines the notation: *"A phase flip comparison looks like
    -- `qpu.z(Q_a < b)`, where the `qpu.z` is shorthand for 'phase flip the parts of the
    -- superposition where'."* So the comparison's RESULT must be PHASED.
    -- ⚠ THIS GADGET COMPUTED THE PREDICATE INTO THE FLAG AND THEN MEASURED IT AWAY, emitting no
    -- phase gate at all — the whole conditional comparison was a no-op on the state, and the
    -- 0.5-weighted lookup+comparison the paper charges for it bought nothing. Invisible to
    -- `runOn` (a phase moves no bits) and to every cost guard (`Z` is Clifford, and they count
    -- Toffoli). The `Circ.Z` below is that missing phase flip.
    -- ★★★★★★ THE Z-BASIS FLAG RELEASE IS REPAIRED — AND IT NEEDED NO NEW GADGET, ONLY ORDERING.
    -- ⚠ THE NOTE THAT STOOD HERE WAS WRONG. It said a faithful release "needs a reversible
    -- uncompute of `gidneyCompareRaw`'s flag, which this vocabulary does not have". The uncompute
    -- is just the SECOND COPY of the same `CX carry → flag`; what blocked it was that
    -- `gidneyCompareRaw` runs `gidneyMeasReverse` FIRST, releasing the carry before anything could
    -- use it. Inlining the sweep and putting the phase BETWEEN the two CXs fixes it outright.
    --
    -- ★ WHY THIS IS THE PAPER'S OBJECT. py NEVER measures the comparison predicate: py:244/292/318
    -- are `qpu.z(<pred>)`, and main.tex:1298 defines that as *"phase flip the parts of the
    -- superposition where"* — a PHASE, with no ancilla in the source language at all. The flag is
    -- OUR device for realising it, so it must be uncomputed REVERSIBLY (main.tex:1293 requires
    -- every register and kickback phase uncomputed). The earlier note also mis-identified py:242's
    -- `mx_rz` as this release: that is the WRAP bit, released by `gidneyModAddBack`.
    --
    -- ★ THE ALGEBRA: `CX c t ⨾ Z t ⨾ CX c t = Z t · Z c`, since the net basis phase is
    -- `(-1)^(t ⊕ c) = (-1)^t (-1)^c`. The flag `t` enters at |0⟩ and returns to |0⟩, so this is
    -- exactly `Z carry` — the phase flip py asks for, with the ancilla cleanly returned.
    -- Verified numerically before this edit: on every reachable input (flag = |0⟩) the old and new
    -- bodies agree on ALL bit values, while the carry's purity goes 0.5 → 1.0 and its coherence
    -- 0.0 → 0.5. The old `mz` did not change any value; it DESTROYED COHERENCE.
    --
    -- ⚠ INVISIBLE TO EVERY VALUE RAIL, WHICH IS HOW IT SURVIVED: `mz` clears the flag and so does
    -- the second `CX`, so `runOn`/`applyNat`/`denote`/`dSem` cannot tell the two apart, and every
    -- cost guard counts Toffoli while `Z`/`CX` are Clifford.
    --
    -- ★ ORDERING IS LOAD-BEARING: the second `CX` reads the carry wire `3(n-1)+2`, which
    -- `gidneyMeasReverse` releases, so the reverse sweep MUST come last. `Circ.Z` acts on the flag
    -- `3n+2`, disjoint from the carry band, so moving it earlier is a commutation.
    -- ★ `gidneyCompareRaw` is left BYTE-IDENTICAL but is no longer called from here.
    -- ⚠ NOT closed by this: `gidneyMeasReverse`'s own carry releases are still Z-basis
    -- (`GidneyPrograms.lean:109-120`) — the separately recorded measured-adder defect.
  , { name := "gidneyCompare", params := ["n","cb"]
    , doc := "carry sweep ; copy carry to flag ; PHASE FLIP (py's `qpu.z`) ; UNcopy ; measured reverse"
    , body := gc "gidneyForward" [v "n"]
              ⨾ CX (add (mul n3 (sub (v "n") n1)) n2) (add (mul n3 (v "n")) n2)
              ⨾ Circ.Z (add (mul n3 (v "n")) n2)
              ⨾ CX (add (mul n3 (sub (v "n") n1)) n2) (add (mul n3 (v "n")) n2)
              ⨾ gc "gidneyMeasReverse" [v "n", v "cb"] }

    -- ★★★ loop4's window, PAPER-FAITHFUL. `contigReduceGate` (GidneyPrograms.lean) spells out
    -- what the reduce is — "copy the borrow bit to the flag ; masked add-back of trunc ; release
    -- the flag" — and that is precisely `gidneyModAddRegMeas`'s second half. So NO separate
    -- comparator is needed for the reduction: the subtract's own borrow IS the comparison.
    -- The accumulation is modular in `Z/trunc` with `trunc = N >> t` a GENERIC integer
    -- (detailed_example_code.py:232,239-240), so the keystone applies with `p := trunc`.
    -- loop1's window step: the power-product lookup, the measured add, and the RELEASE (A3).
  , { name := "ventCorrectAt"
    , params := ["mBase","stride","width","tgtBase","tgtStride"]
    , doc := "py:297-298 `qpu.cz(Q_helper, phase_mask)` — BITWISE CZ against a classical mask"
      -- ★★★★★ py:297-298 is
      --     phase_mask = qpu.pop_uncompute_info()
      --     qpu.cz(Q_helper, phase_mask)
      -- `phase_mask` is CLASSICAL — the X-basis outcomes loop3 pushed at py:205-206
      -- (`qpu.push_uncompute_info(Q_helper.mx_rz())`). A CZ between a register and a classical
      -- mask is BITWISE: `Z` on wire `b` iff mask bit `b` is set. No table, no power products.
      --
      -- ⚠ THE RETIRED SHAPE CALLED `maskedPhaseFlips` — a table-driven pattern needing a
      -- `powerProduct` band — WITH NO `powerProduct` BEFORE IT. `phaseupPP` releases its band to
      -- |0…0⟩, so every CZ carried a ZERO CONTROL: measured `writeWires = []`, `toff = 0`,
      -- 0/64 seeds changed. Optimization #4 was an EXACT IDENTITY. The defect was reading the
      -- python's `cz(register, classical)` as a lookup when it is a plain bitwise pairing.
      --
      -- ★ `Circ.mz q = measure q q ; cif q (X q)` — the classical slot index IS the wire index,
      -- so loop3's `mzDescending [ell+1, helpBase, 3]` leaves mask bit `b` in slot
      -- `helpBase + 3b`, which is what this reads. Toffoli-free, as every phase correction here is.
    , body := forRange "b" n0 (v "width")
                (Circ.cif (add (v "mBase") (mul (v "stride") (v "b")))
                  (Circ.Z (add (v "tgtBase") (mul (v "tgtStride") (v "b"))))) }
  , { name := "gidneyModAddRegMeasKeep", params := ["bits","p","cb"]
    , doc := "carry-keeping keystone: the weld baseline for `gidneyModAddRegMeas`"
    , body :=
        gc "gidneyAddMeasured" [add (v "bits") n1, v "cb"]
        ⨾ gc "mzDescending" [add (v "bits") n1, n0, n3, v "cb"]
        ⨾ CX (add (mul n3 (v "bits")) n1) (add (mul n3 (add (v "bits") n1)) n2)
        ⨾ gc "conditionalAddP"
             [ add (v "bits") n1, add (mul n3 (add (v "bits") n1)) n2, v "p", v "cb" ]
        ⨾ Circ.mz (add (mul n3 (add (v "bits") n1)) n2) }
  ]

/-! ## Residue arithmetic: primitive roots and the `D_{p,k}` discrete logs -/

def gBase : Nat := 2
private def primeFactorsOf (n : Nat) : List Nat :=
  let rec go (m d : Nat) (fuel : Nat) (acc : List Nat) : List Nat :=
    match fuel with
    | 0 => if m > 1 then acc ++ [m] else acc
    | fuel + 1 =>
        if d * d > m then (if m > 1 then acc ++ [m] else acc)
        else if m % d == 0 then
          go (Nat.rec m (fun _ r => if r % d == 0 then r / d else r) 20) (d + 1) fuel (acc ++ [d])
        else go m (d + 1) fuel acc
  go n 2 512 []
private def isPrimRoot (g p : Nat) : Bool :=
  (primeFactorsOf (p - 1)).all fun q =>
    FormalRV.Shor.Program.Gidney2025Residue.powMod g ((p - 1) / q) p != 1
private def primRootOf (p : Nat) : Nat :=
  ((List.range 48).map (· + 2)).findSome? (fun g => if isPrimRoot g p then some g else none)
    |>.getD 0
private def dlogsOf (gp p : Nat) (targets : List Nat) : List Nat :=
  let found := (List.range (p - 1)).foldl
    (fun (st : Nat × List (Nat × Nat)) d =>
      let cur := st.1
      let hits := targets.filterMap (fun tg =>
        if tg % p == cur && !(st.2.any (fun e => e.1 == tg)) then some (tg, d) else none)
      (cur * gp % p, st.2 ++ hits)) (1, [])
  targets.map fun tg => (found.2.find? (fun e => e.1 == tg)).map (·.2) |>.getD 0
private def mOf (k : Nat) : Nat :=
  FormalRV.Shor.Program.Gidney2025Residue.powMod gBase (2 ^ k)
    FormalRV.Shor.Program.Gidney2025Residue.N

/-! ### ★★★★★ EKERÅ–HÅSTAD'S SECOND BASE

main.tex:830-833, verbatim: *"A classical value `g` is chosen … A second classical value
`h = g^{N-1} mod N` is derived from `g` and `N`. An `n/2 + ⌈n/(2s)⌉` qubit register (`x`) is
prepared into a uniform superposition. An `⌈n/(2s)⌉` qubit register (`y`) is similarly prepared…
The value `g^x h^y (mod N)` is computed under superposition."*

So the modexp's exponent register is a CONCATENATION of two registers over two DIFFERENT bases,
and the per-prime discrete log the algorithm accumulates is

    dlog_{g_p}(g^x h^y mod N mod p) = Σ_k D^g_{p,k}·x_k + Σ_k D^h_{p,k}·y_k

— one `D` table per base. `D^h` is `D^g`'s construction with `h` in place of `g`, so the whole
structure is a DATA change: same `loop1`, same windows, same telescoping, second table. -/

/-- `h = g^(N-1) mod N` — main.tex:831's second base. -/
def hBase : Nat :=
  FormalRV.Shor.Program.Gidney2025Residue.powMod gBase
    (FormalRV.Shor.Program.Gidney2025Residue.N - 1)
    FormalRV.Shor.Program.Gidney2025Residue.N

private def hOf (k : Nat) : Nat :=
  FormalRV.Shor.Program.Gidney2025Residue.powMod hBase (2 ^ k)
    FormalRV.Shor.Program.Gidney2025Residue.N
def rootTableOf (P : List Nat) : List Nat := P.map primRootOf
def dTableOf (P : List Nat) : List (List Nat) :=
  P.map fun q => dlogsOf (primRootOf q) q ((List.range 16).map fun k => mOf k % q)
/-- `D^h_{p,k} = dlog(g_p, h^(2^k) mod N, p)` — the `y` register's table. Same shape as
    `dTableOf`, `h` in place of `g`. -/
def dTableHOf (P : List Nat) : List (List Nat) :=
  P.map fun q => dlogsOf (primRootOf q) q ((List.range 16).map fun k => hOf k % q)
/-- The instance's primitive roots, computed ONCE. ⚠ `primRootOf` is `O(ω(p-1))` modexps, but
    `dlogsOf` is `O(p)` per prime — both must stay at the TOP LEVEL, never inside a table query. -/
def rootTable : List Nat := rootTableOf FormalRV.Shor.Program.Gidney2025Residue.P

/-- `D_{p,k} = dlog(g_p, g^(2^k) mod N, p)` for the instance's primes, computed ONCE. -/
def dTable : List (List Nat) := dTableOf FormalRV.Shor.Program.Gidney2025Residue.P

/-- `D^h_{p,k} = dlog(g_p, h^(2^k) mod N, p)` — Ekerå–Håstad's `y` register, computed ONCE.
    ⚠ Same `O(p)` cost per prime as `dTable`; both must stay at the TOP LEVEL. -/
def dTableH : List (List Nat) := dTableHOf FormalRV.Shor.Program.Gidney2025Residue.P

end FormalRV.Shor.Program.Gidney2025Vocab
