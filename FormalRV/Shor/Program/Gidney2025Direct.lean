
/-
# Gidney 2025 (arXiv 2505.15917) — a DIRECT TRANSCRIPTION of `detailed_example_code.py`

This module exists because the previous attempt (`Gidney2025Full`) was built by ANALOGY — from
repo gadgets, cost tables, and the paper's prose — and then patched toward the source one function
at a time as audits found defects. That does not converge: every patch is derived from the last
complaint rather than from the source, so fixing one stage leaves the next inconsistent with it.
Four audits found defects after completeness was reported each time.

## The rule this file follows

**Structure comes from the Python; the repo supplies only vocabulary.**

  * Seven Python functions → seven gadgets, SAME names, SAME parameter order, SAME statement order.
  * Every gadget carries the Python it transcribes, verbatim, immediately above it.
  * Registers are exactly the five `qpu.alloc_quint` allocations, i.e. `Gidney2025Layout.Regs`.
  * Tables are indexed exactly as Python indexes them (`lookup1[i,j]`, `lookup3a[i,j,k]`, …), so
    the circuit and its data cannot drift apart.

If a line of Lean here has no line of Python above it, that is a defect.

## Source

`Library/2505.15917/source/assets/gen/detailed_example_code.py`, 354 lines, read end to end.
-/
-- ★ the ALREADY-FORMALIZED keystone, with its proven `gidneyModAddRegMeasured_correct`.
-- Imported so the weld below anchors this transcription to a repo theorem.
import FormalRV.Arithmetic.ModularAdder.GidneyModAddReg
import FormalRV.Shor.Program.Gidney2025Vocab

namespace FormalRV.Shor.Program.Gidney2025Direct

/-! # ⚠⚠⚠⚠⚠ THE PHASE LAYER IS BROKEN — sweep of 2026-07-28. DO NOT TRUST ANY PHASE ANGLE.

The VALUE layer: all six python functions have model ⊨ docstring, FIVE of the six have
circuit == model (unloop3's comparison reads a register `mzDescending` forces to 0 — see the note
at that guard; its circuit-level evidence is the end-to-end `Q_result` run, which diverges if
unloop3 fails to clear `Q_residue` between primes), the modexp runs end to end leaving
`Q_dlog = 0`, `Q_helper = 0` (py's own assertions) AND `Q_result` equal to the composed reference
model, the comparison-only reads land in their declared cubes, and there is no power-product
collision.

⚠⚠⚠ THAT PARAGRAPH USED TO BE AN OVERCLAIM, TWICE OVER, AND BOTH REASONS ARE WORTH KEEPING:
  (i) `gOnePrime` passed `idx "Pm1" i` (bound in NO ArrEnv → silently 0) and `idx "Pmod" i`
      (bound to the leftover fixture `[7,11,13,17]`, not `pAt i`) as the moduli. FIXED — `baseArrs`
      binds both from `pAt`, and MODE 2 now refuses an unbound array symbol.
 (ii) the end-to-end guard read only `Q_dlog` and `Q_helper`, which `mzDescending` forces to 0
      UNCONDITIONALLY, so it was VACUOUS. FIXED — it reads `Q_result`, the register
      `approx_modexp` RETURNS, against `pyApproxModexp`, with an anti-vacuity clause.

The PHASE layer was likewise broken. `Circ.runOn` — a BIT-VALUE semantics with no amplitudes —
could never have detected it. Of the five findings, P1/P2/P3/P5 are fixed STRUCTURALLY (§6 guards
the EMITTED GATES, the only check a phase defect cannot hide from); ⚠ P4 IS NOT FIXED — see below.
The findings are kept because the DEFECT CLASS is the lesson, not the individual bugs.

  ✅ P1 FIXED — the vent is a BITWISE CZ, not a lookup. py:297-298 is
     `phase_mask = qpu.pop_uncompute_info()` ; `qpu.cz(Q_helper, phase_mask)`, and `phase_mask` is
     CLASSICAL: the X-basis outcomes loop3 pushed at py:205-206. A CZ between a register and a
     classical mask is bitwise — `Z` on wire `b` iff mask bit `b` is set — so it needs no table and
     no power products. Since `Circ.mz q = measure q q ; cif q (X q)` makes the classical slot
     index equal the wire index, loop3's `mzDescending [ell+1, helpBase, 3]` leaves mask bit `b`
     in slot `helpBase + 3b`, which is exactly what the vent now reads.

  ✅ P2/P3 FIXED — `Tbar` is now `phaseAt`, flat over the SAME index space as `Tanf`, so a band
     offset means the same thing to both readers.

  ✅ P4 FIXED — AND IT HAD BEEN CLAIMED FIXED ONCE BEFORE WHILE IT WAS NOT. `gUnloop3` declared a
     `ventC` parameter and NEVER REFERENCED IT: the cleanup `phaseupPP` passed `v "tOff"`.
     An UNUSED parameter is invisible to a `freeVars ⊆ params` scope check — the containment
     holds vacuously. The DUAL check (every declared param is USED) is what catches it, and it is
     now MODE 4 in §7, running over the top-level defs as well as the gadget records.
     ⚠ P1 is fixed STRUCTURALLY only: §6 checks WHICH classical slots control WHICH `Z`s, not
     their RUNTIME VALUES. If those slots are 0 when the vent fires, it is still a runtime
     identity. Unverified either way — `runOn` can measure it, no guard does.

  ✅ P5 FIXED — `gUnloop3Step` pass 2 vents on LOOP3's `lookup3a` cube (py:305-306 pops the table
     loop3 pushed at py:202), pass 1 on its own fresh `lookup3b` (py:280). Threaded as `ventOff`,
     supplied per pass, with `ventA` carrying loop3's band base.

  ★★★★★ AND THE DEFECT THE P5 GUARD UNCOVERED WHILE FIXING P5: `gUnloop3Step`'s body referenced
     `ventOff` while its `params` list did not declare it. `GExpr.eval` resolves an unbound var
     via `.getD 0` — SILENTLY ZERO — so every vent read band 0 and the callers' carefully
     distinguished offsets were all discarded. Nothing failed: not the build, not
     `callsWellFormed` (ARITY, not SCOPE), not any value guard. In a DSL whose variable lookup has
     a total default, a typo in a binder is not a type error but a silent semantic change. §6 now
     carries a scope guard over every gadget in both environments.

── the findings as originally measured ──────────────────────────────────────────────────────────

  P1. ★★★ `ventCorrectAt` WAS AN EXACT IDENTITY. It called `maskedPhaseFlips` with NO
      `powerProduct` before it, and `phaseupPP` returns its whole power-product band to |0…0⟩
      (`powerProductRelease`). So every CZ it emits has a ZERO control.
      MEASURED: `writeWires = []`, `toff = 0`, and 0/64 seeds change. The vent — the paper's
      optimization #4 — currently does NOTHING.

  P2. ★★★ `Tbar` IS BOUND AT THE WRONG WIDTHS. `baseArrs` binds
      `tbarBanded 2 2 2`, matching NEITHER `smallD` (3,2,3) NOR `rsaD` (6,3,5). A word from that
      call carries 2–4 bits where a 5- or 6-bit phaseup needs 8–32, so ≥ 75% of every masked-phase
      pattern is structurally absent. MEASURED: an rsaD 6-bit phaseup emits 4 CZs out of 64;
      loop4's 5-bit phaseup emits 2 of 32.

  P3. ★★★ EVERY PHASEUP `tOff` IS A `Tanf` OFFSET FED TO A `Tbar` READER BANDED BY THE DELETED
      MODULE. `tbarBanded` dispatches on `idx % 4096` using `Gidney2025Full`'s `tbLoop4`/
      `tbUnloop3`/`tbCleanup`/`tbVent` layout — the module this file replaced. The §1b offsets have
      no relation to it, so at rsaD essentially every phased site reads the wrong band.

  P4. `gUnloop3`'s cleanup phaseup read `offL3b` rather than loop3's startup vent.

  P5. `gUnloop3Step`'s PASS 2 vent read unloop3's own band rather than the table POPPED from
      loop3 (`phase_table`, pushed at py:202).

  ⚠ P6. **OPEN, AND DELIBERATELY NOT REPAIRED HERE.** py:290 (pass 1) is `if not_phase_wrap:` and
      py:316 (pass 2) is `if phase_wrap ^ not_phase_wrap:`; `gUnloop3` calls the SAME
      `gUnloop3Step` for both, so the XOR is ABSENT. A line-by-line diff of py:277-295 against
      py:302-321 shows the guard is the ONLY unmodelled difference — `tOff`/`ventOff` already
      carry the table and vent differences (that was P5).
      ⚠ It is UNREPRESENTABLE at this layout, not merely untranscribed: `phase_wrap` lands in the
      per-step scratch slot `3(ell+1)+2` and is overwritten `(W3a-2)·W3b` times inside `gLoop3`
      alone. §6/P6a–P6d measure this at two parameter points and pin the negative control that
      separates it from the `table.vent` band the `:900-903` hoist DID make absolute.
      ⇒ A faithful repair needs `(W3a-2)·W3b` fresh record slots — a LAYOUT change, which is a
      larger edit than the four repairs above and is not made in this pass.

★ COST was never affected: phases are Toffoli-free, so the resource figures stand unchanged
  through all five fixes.
★ THE STANDING OBLIGATION (§6): for any gadget whose contribution is purely a phase, assert
  something about the EMITTED GATES — how many, on which wires, under which classical controls —
  and give every load-bearing parameter a NEGATIVE CONTROL showing the circuit CHANGES when it
  changes. Value-level agreement with a reference model is not evidence about phases and must
  never be reported as if it were.
★ STILL OUT OF REACH: these guards establish that the phase gates are PRESENT, CONTROLLED by the
  right classical slots, and SENSITIVE to the right bands. They do not establish that the phases
  are the correct ANGLES, nor that the corrections compose to the identity the paper needs —
  that requires `denote` and the density-level machinery, not `runOn`.
-/

/-! # ⚠⚠⚠ VERDICT, 2026-07-28 — the audit's four QUANTUM gaps, and where each now stands

QUESTION ASKED: "do we have a paper-faithful FULL Shor's algorithm spec?"
ANSWER, 2026-07-28 (adversarial audit, 7 lenses): **NO** — a faithful transcription of the
APPROXIMATE MODULAR EXPONENTIATION, with a mis-bound driver and four named quantum gaps above it.
ANSWER NOW: the four gaps are CLOSED as circuit STRUCTURE and as VALUE semantics, and the residual
is stated precisely in "WHAT IS STILL NOT ESTABLISHED" below. It is not "yes" without that block.

★ SCOPE, SET BY THE OWNER 2026-07-28: THIS LANGUAGE EXPRESSES THE PARAMETRIC **QUANTUM**
CIRCUIT. Classical post-processing — lattice/CVP recovery of the short discrete log, the
factor-extraction quadratic, multi-shot aggregation — IS OUT OF SCOPE and is NOT a gap in this
file. "Full Shor" here means the full quantum circuit from |0…0⟩: input superposition, modular
exponentiation, and frequency-basis readout, with every wire and gate parametric.
⚠ Classical FEEDFORWARD *inside* the circuit is IN scope — `cif`, deferred measurement, and the
adaptive angles of the semiclassical QFT are quantum-circuit syntax, not post-processing.

WHAT HOLDS (do not re-litigate these):
  • `gApproxModexp` is a genuine statement-for-statement transcription of the python; all seven
    functions match in order, including loop2-descending / unloop2-ascending, `range(2,W3a)[::-1]`
    reindexed as `j = t+2`, dlog-HIGH/result-LOW addressing, the |P|+1-th loop1, py:23-27 scatter.
  • The circuit is genuinely PARAMETRIC (`|P|`, `m`, windows, `D`, `ell`, `f`, `s` are `GExpr`s),
    with band disjointness checked on a grid that includes the real RSA-2048 tuple.
  • The AST cost walk is real: all six per-prime numbers reproduce from the walk at `rsaD`, and
    the ½-weighting lands on exactly the paper's 0.5-weighted conditional lookup+comparison.
  • The keystone modular adder is gate-for-gate `GidneyModAddReg.gidneyModAddRegMeasured`.
  • The three driver defects D1/D2/D3 of that audit (unbound `Pm1`, fixture `Pmod`, unused
    `ventC`) are fixed, and MODE 1-4 in §7 are the standing obligations that keep them fixed.

★★★★★ THE FOUR GAPS, AND THE FIX FOR EACH

  G1 — X-BASIS MEASUREMENT.  Every `mx_rz` / `del_measure_x` was transcribed as a Z-basis
       `Circ.mz`; main.tex:1289-1291 is explicit they are X-basis, and a Z-basis measurement of a
       lookup output COLLAPSES THE ADDRESS it is entangled with.
       FIX: `mxDescending` (`Gidney2025Vocab`) — `H ; measure ; cif X`, the same shape
       `ge2021Unlookup` and `powerProductRelease` already use — at the `mx_rz` sites, with the
       three `del_by_equal_to(0)` sites deliberately LEFT Z-basis: those deallocate a register
       already asserted zero, and making them X-basis would be a different and wrong circuit.
       ⚠ INVISIBLE TO EVERY VALUE GUARD: `runAt` reads `H` as the identity, so `H ; mz` and `mz`
       have the same bit-value semantics. §6b guards the EMITTED GATES, partitioned BY BAND, with
       both directions pinned and a negative control.
       ★ THE WRAP BIT IS AN `mx_rz` TOO (py:201, :242, :288, :314), and G1 originally missed it:
       only the lookup-OUTPUT releases were converted. It is the keystone's closing release of the
       flag, now X-basis — which is also what makes §7's ½-weighting of the `cif` bodies legitimate,
       since the paper halves them precisely because the branch reads a uniformly random X-basis
       outcome, and a Z-basis flag is a deterministic function of the data.
       ★★★ AND THE KEYSTONE IS NOW SPLIT (`gidneyModAddSub` / `gidneyModAddBack`) so that release
       happens OUTSIDE the `embed`. `Circ.embed` does not shift classical slots, so inside it the
       lookup's X-basis outcomes landed on slots `3k` — the same low slots every embedded adder
       overwrites — and no vent could read them. Hoisted, they land on `base + 3k` and py:321's
       deferred phase payment becomes expressible. Toffoli is unchanged; the weld baseline
       `gidneyModAddRegMeasKeep` is untouched.
       ★ A REAL DEFECT SURFACED WHILE FIXING IT: the keystone's own release of its read register —
       the band `lookupPP` writes at every call site — was Z-basis, and a redundant SECOND release
       stood at three call sites with no line of python above it. The release is now X-basis inside
       the keystone (`gidneyModAddRegMeasKeep`, the WELD BASELINE, is untouched) and the three
       redundant ones are deleted.

  G2 — EKERÅ–HÅSTAD TWO-BASE STRUCTURE.  Single base `g = 2`; no `h = g^(N-1)`, so `g^x · h^y`
       (main.tex:835) was absent, and the register split was 50/50 where main.tex:830-833 requires
       1152/128 at RSA-2048.
       FIX: `dTableH` (`Gidney2025Vocab`) is `dTable` over `h`; `dAtEH` selects the base PER
       EXPONENT BIT at the boundary `mx`; `mxOf`/`myOf` derive the split from `(m, s)` and
       reproduce the paper's own 1152/128 at `s = 8`. Guards: the two-base and one-base models
       AGREE below `2^mx` and DIFFER above it, `D^g ≠ D^h` on every prime, and the `|P|+1` loop1
       calls still telescope to zero with the mixed tables.

  G3 — ADAPTIVE ANGLES (the genuine language gap).  `QftC k = (k · 2654435761) % 1048576` was a
       Knuth hash of the STAGE INDEX with the WRONG ARITY: an adaptive angle is a function of the
       MEASUREMENT RECORD, and `GExpr.eval` is pure over `(VarEnv, ArrEnv)`, so no binding of
       `QftC` could ever have been right. It is DELETED, not rebound.
       FIX, AND WHY THIS CUT: **no new `Circ` constructor.** `cif c (CX flag t)` already means
       "XOR `flag` into `t` if classical bit `c`", and a controlled constant-addition is exactly a
       masked load taken one bit at a time — so `gradLoadC` reads the constant's bits from
       CLASSICAL SLOTS the circuit itself measured. A "add the classical register at `src` into
       the quantum register at `dst`" node was the alternative; it would have needed a new arm in
       `runAt`, `denote`, `applyNat`, `cost?`, `toGate?`, `reverse`, `instantiate`, `flatC` and a
       dozen other TOTAL matches, several of which have catch-all arms that would have absorbed it
       as a silent identity. The angle alignment is DERIVED in §2 (Griffiths–Niu against
       main.tex:1610's `−C/2^g` kickback) so the wire indices are checkable rather than asserted,
       and the `min(g−1, ·)` truncation IS the approximate QFT of main.tex:1675.
       ★ TWO REAL DEFECTS SURFACED: `gGradientPrep` prepared the gradient on the adder's ADDEND
       wires `+3i`, which the constant load then overwrites — so the kickback added a constant to
       |0…0⟩ and phased nothing; and `Circ.embed` does not shift classical slots, so the kickback
       adder's internal `mz`s would have clobbered the live measurement record. The first is fixed
       by moving the state to `+3i+1`; the second by pinning `gradBase = 0` in `layoutD`, which is
       guarded in §6c with a negative control.

  G4 — VACUOUS GUARDS / `Q_result` NEVER READ.  The flagship end-to-end guard and the unloop3
       circuit-vs-model guard both read `Q_dlog` / `Q_helper`, which `mzDescending` forces to 0
       UNCONDITIONALLY, so a program doing no table arithmetic passed them.
       FIX: `pyApproxModexp` composes FIVE of the six verified `pyLoop*` models — loop1, loop2,
       loop3, loop4, unloop2 — and the end-to-end guard reads `Q_result`, the register
       `approx_modexp` RETURNS, against it, plus an explicit ANTI-VACUITY guard that the model is
       non-constant and nonzero in the exponent, and a sample that STRADDLES `mx` so the circuit
       exercises the `h` table. The `Q_dlog = 0` / `Q_helper = 0` clauses are kept (they are
       py:91 / py:207's own assertions) but they are no longer the evidence.
       ⚠⚠ WHAT G4 DOES **NOT** REACH, stated because an earlier draft of this block claimed it did:
       the end-to-end guard is INSENSITIVE TO `gUnloop3`'s ARITHMETIC. `gUnloop3` force-clears
       `Q_residue` unconditionally at its end, so no error inside it can propagate to anything the
       guard reads, and the composition deliberately omits `pyUnloop3` for exactly that reason.
       unloop3's own circuit-vs-model guard is likewise a forced-zero helper read. So `circuit ==
       model` stands at FIVE of six, and unloop3's circuit-level evidence is structural only:
       band containment, the §6b measurement-basis counts, and §6/P1's vent census.

★★★ WHAT IS STILL NOT ESTABLISHED — read this before quoting anything above

  • **PHASE ANGLES — PARTLY REACHED, AND THE BOUNDARY MOVED.** It is NOT true that `runOn`'s
    blindness puts the whole phase layer out of reach, and treating it that way cost this file
    months. A phaseup is DIAGONAL, so its action is a PARITY over the emitted CZs — decidable
    arithmetic, which §6d now checks: the emitted network realises `(-1)^(T[H][L])` at every
    address, against the paper's own transform (main.tex:1473), with the retired fixture as a
    negative control. Likewise the readout's angle alignment is an integer identity (§2), and the
    measurement BASIS is a property of the emitted gate list (§6b).
    WHAT REMAINS OUT OF REACH is only the genuinely NON-diagonal: interference, the QPE success
    bound, and whether the corrections compose to the identity across the whole program. Those
    need `denote` and density-level machinery. `phaseAt` is no longer bound to anything.
  • **THE CONDITIONAL COMPARISON'S FLAG IS RELEASED IN THE Z BASIS.** py's `qpu.z(predicate)`
    phase flip IS now emitted (`gidneyCompare`), but the flag carrying the predicate is then
    measure-and-reset in the Z basis while still entangled with the register. A faithful release
    needs a reversible uncompute of `gidneyCompareRaw`'s flag, which this vocabulary lacks.
  • **loop1's LAST WINDOW OVERRUNS `Q_exponent`** by `W1·w1 − m` wires (4 at `rsaD`), because the
    circuit follows the paper's uniform-`w₁` cost row while py's slice truncates. The two
    references disagree; §8 pins the overrun's size rather than picking a side silently.
  • **THE GIDNEY ADDER'S OWN CARRY RELEASE IS STILL Z-BASIS**
    (`gidneyMeasInteriorRev` / `gidneyMeasFirstRev`, GidneyPrograms.lean:109-120). Those gadgets
    are welded gate-for-gate to a PROVEN repo object, so changing them is a change to that object
    rather than to this transcription. §6b COUNTS this residual rather than leaving it implied.
  • **THE `mxOf`/`myOf` CLOSED FORM IS CONDITIONAL**: it reproduces main.tex:832-833's
    `n/2 + ⌈n/(2s)⌉` / `⌈n/(2s)⌉` exactly when `s ∣ n/2`, which holds at every row the paper
    tabulates (all powers of two) and fails otherwise. §5 guards an out-of-regime row that
    FAILS so this is demonstrated, but the split is NOT a general formula.
  • **RESIDUE DATA COVERS 16 EXPONENT BITS** (`dTableBits`), for both `D^g` and `D^h`; the CIRCUIT
    is parametric in `m` but the TABLES are not, because `dlogsOf` costs one `O(p)` pass per prime.
    Same stated scope limit as the 6-prime instance against `|P| = 20806`.
  • **NO WHOLE-PROGRAM COST AT RSA SCALE**: `gLoop1` alone unrolls to ~1.24M AST nodes, and
    `20806` never multiplies a count, so the paper's 6.5e9/factoring is never compared to THIS AST.
  • **0 THEOREMS, 0 LEMMAS.** Everything here is a `#guard` — an `unsafe evalExpr` at a concrete
    parameter setting. Parametric claims are checked on GRIDS, not proved.
-/

/-! # ✅ The 2026-07-28 re-audit is CLOSED — all three findings fixed

  ✅ `dAtD` WRAPPED (`i % dTable.length`), so the `|P|+1`-th loop1 call added
     `D_{p_{|P| mod 6},k}` instead of 0 and the calls did not telescope to zero. py:91's
     `del_by_equal_to(0)` would then have COLLAPSED THE EXPONENT SUPERPOSITION.
     ⚠ Cutting off at `dTable.length` is NOT the fix — a no-op at `smallD` (P=2<6), and at `rsaD`
     it zeroes every prime past the 6th. The cutoff is the DRIVER'S OWN `|P|`, threaded through.
  ✅ unloop3's CONDITIONAL COMPARISON read the next step's cube (and, at the last step, `lookup4`).
     py:292/318 re-read `table1`, so unloop3 needs TWO tables per step — `nL3b = 4·W3a·W3b`, two
     cubes per step, with the second slot holding the RAW magnitude the comparison wants.
  ✅ Every loop3/unloop3 guard ran at EVEN `W3a`. The band-containment guard now includes THREE
     odd settings, `rsaD`'s `W3a = 7` among them.

★ THE OBLIGATION THAT WAS MISSING, now standing: **a lookup whose result is only PHASED still has
to read the right row.** `circuit == model` cannot see it — `gidneyCompare` never writes its
target — so the emitted OFFSET RANGE must be checked against the band, parametrically and at both
parities.
-/


open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open FormalRV.Shor.Program.Gidney2025Vocab
open GExpr Circ

private def v (s : String) : GExpr := var s
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
private def n0 : GExpr := lit 0
private def n1 : GExpr := lit 1
private def n2 : GExpr := lit 2
private def n3 : GExpr := lit 3

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. The register model — the five `alloc_quint` calls, and nothing else

```python
Q_dlog   = qpu.alloc_quint(length=conf.len_dlog_accumulator)
Q_result = qpu.alloc_quint(length=conf.len_accumulator + 1,
                           scatter=True, scatter_range=1 << conf.mask_bits)
# inside loop3:
Q_result_l3 = qpu.alloc_quint(length=modulus.bit_length() + 1)   # returned as Q_residue
Q_helper    = qpu.alloc_quint(length=modulus.bit_length() + 1)
# inside unloop3:
Q_helper    = qpu.alloc_quint(length=modulus.bit_length() + 1)
```
plus `Q_exponent`, which is a parameter, read-only throughout.

⚠ THINGS THE PREVIOUS ATTEMPT INVENTED AND THIS ONE DOES NOT HAVE:
  * a `Q_residue` band separate from loop3's result, and a `copyResidueUp` to move between them.
    `Q_residue` IS loop3's returned register; loop4 reads it directly and unloop3 frees it.
  * a per-prime vent band. `loop1_vent` is ONE table shared across all primes, indexed by window
    `j` only, and cleared once OUTSIDE the prime loop.
  * a separate register for `Q_compressed`. It is `Q_target[:n]`, a SLICE of `Q_dlog`.

Registers that are added into live on the Gidney stride-3 frame (value bit `i` at `base+3i+1`,
addend at `base+3i`, carry at `base+3i+2`); `Q_exponent` is contiguous and read-only. -/

/-- The five registers, as wire bases, in the order the Python allocates them. -/
structure Layout where
  /-- `Q_exponent` — contiguous, READ-ONLY. `m` wires. -/
  expBase  : Nat
  /-- `Q_dlog` — stride-3. `len_dlog_accumulator` value bits. -/
  dlogBase : Nat
  /-- `Q_result` — stride-3. `len_accumulator + 1` value bits, scatter-masked. -/
  accBase  : Nat
  /-- `Q_residue` — stride-3. loop3's returned register, `ell + 1` value bits. -/
  resBase  : Nat
  /-- `Q_helper` — stride-3. loop3's and unloop3's helper (they never coexist). -/
  helpBase : Nat
  /-- scratch: the assembled lookup address. -/
  addrBase : Nat
  /-- scratch: the power-product band, `2^a` wires for the widest address `a`. -/
  ppBase   : Nat
deriving Repr, DecidableEq

/-! ## §1b. ★★★★★ THE TABLE OFFSET ALGEBRA — ONE definition, used by BOTH sides

Every table defect in the previous attempt was the same shape: the CIRCUIT computed a table
offset one way and the ARRAY decoded it another. Four separate instances (loop3's `1 + j·W3 + k`
vs `idx/W3`; loop4's `j·2·2^w4` vs `s/2^w4`; unloop3 based at loop4's band; a missing cube 0).

The cure is structural, not more guards: the offsets are defined ONCE here, in `Nat`, and the
circuit's `GExpr` offsets are DERIVED from the same expressions. `§4` pins that the two agree
pointwise, so a future edit to one that is not mirrored in the other FAILS rather than silently
mis-indexing.

Python's tables and their index signatures, verbatim:

    conf.lookup1[i, j]        loop1        address `w1`
    conf.lookup3c[i]          loop3 start  address `2·w3`
    conf.lookup3a[i, j, k]    loop3 body   address `w3a + w3b = 2·w3`
    conf.lookup3b[i, j, k]    unloop3 p1   address `2·w3`
    conf.lookup4[i, j]        loop4        address `w4`   (+ `table2 = trunc - table`)
-/

/-- Entries in one address cube. -/
def cube (a : Nat) : Nat := 2 ^ a

/-- Per-table block counts, exactly the ranges the Python iterates. -/
def nL1 (W1 : Nat) : Nat := W1                       -- j ∈ [0, num_windows1)
def nL3c : Nat := 1                                  -- one startup table per prime
def nL3a (W3a W3b : Nat) : Nat := W3a * W3b          -- j ∈ [2,W3a), k ∈ [0,W3b) ⇒ index j*W3b+k
-- ★ unloop3 runs TWO passes per round (py:277 `lookup3b`, py:302 `lookup3a`), so its band needs
-- `2·W3a·W3b` cubes — twice loop3's. Sizing it at `W3a·W3b` made `gUnloop3` run past the end of
-- the prime's whole stride and into the NEXT prime's rows.
/-- ★ unloop3 reads TWO tables per step — `table2` for the subtract (py:284/311) and `table1`
    again for the conditional comparison (py:292/318) — across TWO passes per round. So its band
    needs `2 (tables) × 2 (passes) × W3a × W3b` cubes. loop4 already does this (`nL4 = 2·W4`).
    ⚠ At `2·W3a·W3b` the comparison read landed on the NEXT step's addend cube, and at the last
    step of every prime on `offL4` = `lookup4[i,0]`. Invisible to every value guard, because
    `gidneyCompare` never writes its target. -/
def nL3b (W3a W3b : Nat) : Nat := 4 * W3a * W3b
def nL4 (W4 : Nat) : Nat := 2 * W4                   -- table and table2 per window

-- Offsets of each table's block within one prime's band, in entries.
/-- Round `x` up to a multiple of `m`. ★ REQUIRED BY THE MÖBIUS TRANSFORM: `lookupPP` recovers a
    row's cube base as `z - z % 2^a`, so every block base must be a multiple of its own cube size
    or the transform inverts against the wrong cube. -/
def alignUp (x m : Nat) : Nat := (x + m - 1) / m * m

def offL1  : Nat := 0
def offL3c (w1 w3 W1 : Nat) : Nat := alignUp (nL1 W1 * cube w1) (cube (2 * w3))
def offL3a (w1 w3 W1 : Nat) : Nat := offL3c w1 w3 W1 + nL3c * cube (2 * w3)
def offL3b (w1 w3 W1 W3a W3b : Nat) : Nat :=
  offL3a w1 w3 W1 + nL3a W3a W3b * cube (2 * w3)
def offL4 (w1 w3 w4 W1 W3a W3b : Nat) : Nat :=
  alignUp (offL3b w1 w3 W1 W3a W3b + nL3b W3a W3b * cube (2 * w3)) (cube w4)
/-- One prime's whole band. -/
def primeStride (w1 w3 w4 W1 W3a W3b W4 : Nat) : Nat :=
  alignUp (alignUp (alignUp (offL4 w1 w3 w4 W1 W3a W3b + nL4 W4 * cube w4)
                            (cube w1)) (cube (2 * w3))) (cube w4)

/-! ### The same offsets as `GExpr`, for the circuit side -/

private def eCube (a : GExpr) : GExpr := pow n2 a
private def eOffL1 : GExpr := n0
private def eAlign (x m : GExpr) : GExpr := mul (div (sub (add x m) n1) m) m
private def eOffL3c : GExpr :=
  eAlign (mul (v "W1") (eCube (v "w1"))) (eCube (mul n2 (v "w3")))
private def eOffL3a : GExpr := add eOffL3c (eCube (mul n2 (v "w3")))
private def eOffL3b : GExpr :=
  add eOffL3a (mul (mul (v "W3a") (v "W3b")) (eCube (mul n2 (v "w3"))))
-- ★ mirrors `nL3b = 2·W3a·W3b` — unloop3 runs TWO passes per round. The pointwise
-- `GExpr == Nat` guard catches this if the two ever drift.
private def eOffL4 : GExpr :=
  eAlign (add eOffL3b (mul (mul (lit 4) (mul (v "W3a") (v "W3b"))) (eCube (mul n2 (v "w3")))))
         (eCube (v "w4"))
private def ePrimeStride : GExpr :=
  eAlign (eAlign (eAlign (add eOffL4 (mul (mul n2 (v "W4")) (eCube (v "w4"))))
                         (eCube (v "w1"))) (eCube (mul n2 (v "w3")))) (eCube (v "w4"))

/-! ## §1c. THE TABLE VALUES — one Lean function per `conf.lookupN`, same indices

Each is named and indexed exactly as the Python names and indexes it, so a reader can put the two
side by side. Values come from `Gidney2025Residue`'s validated arithmetic and from the paper.

★ THE BIAS CONVENTION, once, here, because getting it wrong cost two audits:
`gidneyModAddRegMeas bits p` ADDS the logical value `b` it is handed, via a read register holding
the BIASED word `2^W - (p - b)`. Python SUBTRACTS its tables (`Q_helper -= table`,
`Q_acc -= table`), and the contract on those tables (py's own docstrings) already folds the
negation in. So the value this file must deliver is **the amount to ADD**, and `biasTo` puts it in
the register's biased form. -/

open FormalRV.Shor.Program.Gidney2025Vocab (dTable dTableH rootTable gBase hBase)

/-- The prime at residue-system index `i`, from the validated instance. -/
def pAt (i : Nat) : Nat :=
  FormalRV.Shor.Program.Gidney2025Residue.P.getD
    (i % FormalRV.Shor.Program.Gidney2025Residue.P.length) 35597

/-- Its primitive root `g_p` (main.tex:914's `dlog(g_p, ·, p)`). -/
def gpAt (i : Nat) : Nat := rootTable.getD (i % rootTable.length) 2

/-- How many exponent bits `dTable` actually covers. ⚠ A HARD SCOPE LIMIT, not a tuning knob:
    `dlogsOf` costs one `O(p)` pass per prime, and its inner target scan makes it `O(p · bits)`.
    At RSA (`m = 1280`, `|P| = 6` here) that is `≈ 2.7×10⁸` operations inside `#guard` evaluation. -/
def dTableBits : Nat := 16

/-- `D_{p,k} = dlog(g_p, g^(2^k) mod N, p)` — main.tex:914.
    ⚠ RETURNS 0 FOR `k ≥ dTableBits`. That is a silent zero, so `§` below guards the index range
    against the parameters actually in use rather than letting a small test hide it. -/
-- ★★★★★ `nP` is the number of primes the DRIVER iterates, NOT `dTable.length`.
-- py:84-88 calls `loop1(..., i = len(conf.periods))` and then `Q_dlog.del_by_equal_to(0)`, so
-- `conf.lookup1[|P|, j]` must be `0 - D_{p_{|P|-1},k}` for the `|P|+1` calls to TELESCOPE TO ZERO.
-- ⚠ The old `dTable.getD (i % dTable.length)` WRAPPED: at `i = |P|` it returned
-- `D_{p_{|P| mod 6},k}`, so `Q_dlog` ended at `S_{p_{|P| mod 6}}` instead of 0 and py's
-- `del_by_equal_to(0)` — emitted here as a Z-basis measure-and-reset — would collapse the
-- exponent superposition.
-- ⚠ CUTTING OFF AT `dTable.length` IS NOT THE FIX: at `smallD` (`P = 2 < 6`) it never triggers,
-- and at `rsaD` it would zero every prime past the 6th, collapsing the running dlog mid-loop.
def dAtD (nP i k : Nat) : Nat :=
  if nP ≤ i then 0 else (dTable.getD (i % dTable.length) []).getD k 0

/-- `D^h_{p,k}` — the SAME function over Ekerå–Håstad's second base `h = g^(N-1) mod N`
    (main.tex:831). Same `nP` cut-off, so the `|P|+1`-th loop1 call still telescopes to zero. -/
def dAtH (nP i k : Nat) : Nat :=
  if nP ≤ i then 0 else (dTableH.getD (i % dTableH.length) []).getD k 0

/-! ### ★★★★★ THE EKERÅ–HÅSTAD REGISTER SPLIT

main.tex:832-833 at parameter `s`: `x` is `n/2 + ⌈n/(2s)⌉` qubits, `y` is `⌈n/(2s)⌉` qubits, and
the modexp computes `g^x · h^y`. So `m = |x| + |y| = n/2 + 2⌈n/(2s)⌉`, and with `h := n/2`,
`|y| = ⌈h/s⌉` gives `m = h + 2|y|`, i.e. `|y| = m/(s+2)` whenever `s ∣ h`.

main.tex:1166 fixes `s = 8` for the `n = 2048` row, where `m = 1280` — and `1280/10 = 128`,
`1280 - 128 = 1152`, exactly the paper's two register sizes. Pinned by a guard in §5. -/

/-- `|y|`, Ekerå–Håstad's SHORT exponent register.

    ⚠⚠ PRECONDITION, STATED BECAUSE THREE PASSING ROWS WOULD OTHERWISE IMPLY GENERALITY:
    this closed form equals `⌈n/(2s)⌉` **exactly when `s ∣ n/2`**, and is WRONG otherwise.
    Proof: put `h := n/2` and `y := ⌈h/s⌉`, so `m = h + 2y`. Then `m / (s+2) = y` iff
    `y(s+2) ≤ h + 2y < (y+1)(s+2)`, i.e. iff `y·s ≤ h < (y+1)s + 2`. But `y = ⌈h/s⌉` gives
    `y·s ≥ h` always, so the left inequality forces `y·s = h`, i.e. `s ∣ h`.
    Measured over `n = 4 … 4096` even and `s ∈ {1,2,3,4,5,8,16}`: exact in 5060 cases, wrong in
    9276, and "exact" coincides with `s ∣ n/2` in every one of the 14336.
    ★ Every parameter row the paper tabulates has `n` and `s` both powers of two, so `s ∣ n/2`
    holds there — main.tex:1166's `n = 2048, s = 8` among them. Outside that regime this is the
    wrong function. §5 guards the paper's own row, two more inside the regime, AND a row outside
    it that FAILS, so the limitation is demonstrated rather than asserted. -/
def myOf (m s : Nat) : Nat := m / (s + 2)
/-- `|x|`, the long one. `mxOf + myOf = m` by construction, at every `(m, s)`. -/
def mxOf (m s : Nat) : Nat := m - myOf m s

/-- ★ **The per-exponent-bit discrete log**, Ekerå–Håstad. `Q_exponent` is the CONCATENATION
    `x ++ y`: bit `k < mx` belongs to `x` and is exponentiated over `g`; bit `k ≥ mx` belongs to
    `y` and is exponentiated over `h`. So `dlog_{g_p}(g^x h^y mod N mod p) = Σₖ D^{(k)}_{p,k'}·eₖ`
    with the base chosen per bit — the ONE place the two-base structure enters the circuit.
    ⚠ `mx = m` degenerates to the single-base program this file had before, which is why the
    guards below sweep exponents on BOTH sides of `mx`. -/
def dAtEH (nP mx i k : Nat) : Nat :=
  if k < mx then dAtD nP i k else dAtH nP i (k - mx)

/-- Put a logical addend `b` into the keystone's biased form for an `M`-wide register mod `m`. -/
def biasTo (M m b : Nat) : Nat := (M - (m - b % m)) % M

/-- `conf.lookup1[i, j]` — loop1. main.tex:915 `S_p = Σₖ D_{p,k}·eₖ`; because `unloop2` exactly
    inverts `loop2`, `Q_dlog` carries the RUNNING sum, so window `j` of prime `i` adds the
    DIFFERENCE that moves `S_{p_{i-1}}` to `S_{p_i}`. Modulus is `Q_dlog`'s own width `2^D`.
    ★ `mx` selects the base per exponent bit (`dAtEH`) — the Ekerå–Håstad `g^x·h^y` structure. -/
def lookup1 (nP mx D w1 i j addr : Nat) : Nat :=
  (List.range w1).foldl
    (fun acc b =>
      if addr.testBit b then
        let k := j * w1 + b
        let cur := dAtEH nP mx i k
        let prev := if i == 0 then 0 else dAtEH nP mx (i - 1) k
        (acc + (cur + 2 ^ D - prev % 2 ^ D)) % 2 ^ D
      else acc) 0

-- `conf.lookup3c[i]` — loop3's startup, py:181-183 `Q_result ^= table[Q_dlog[: 2·w3]]`.
-- A DIRECT power of `g_p`; no accumulator window is involved.
/-- ⚠ NOT BIASED. py's startup is `Q_result ^= table[Q_l]` — an XOR-ASSIGNMENT into a zeroed
    register, not an addend handed to `gidneyModAddRegMeas`. Only the values that feed the
    KEYSTONE (lookup3a, lookup3b, lookup4) carry `biasTo`. Biasing this one shifted `Q_result` by
    a constant, which the circuit-vs-model guard exposed as `got = want + 29939`. -/
def lookup3c (ell i addr : Nat) : Nat :=
  FormalRV.Shor.Program.Gidney2025Residue.powMod (gpAt i) addr (pAt i)

-- `conf.lookup3a[i, j, k]` — loop3's body, py:193-197. The address is
-- `(Q_dlog window j) ++ (Q_result window k)`.
/-- The LOGICAL amount loop3 adds: result-window `k`'s contribution times the dlog window's power
    of `g_p`. Summing over `k` gives `P_{j-1} · X_j`, because `P_{j-1} = Σₖ l0ₖ·2^(k·w3)`. -/
def lookup3aVal (w3 i j k addr : Nat) : Nat :=
  let p := pAt i
  let lHi := addr / 2 ^ w3      -- Q_dlog window
  let lLo := addr % 2 ^ w3      -- Q_result window
  let X := FormalRV.Shor.Program.Gidney2025Residue.powMod (gpAt i) (lHi * 2 ^ (j * w3)) p
  lLo * 2 ^ (k * w3) % p * X % p

def lookup3a (w3 ell i j k addr : Nat) : Nat :=
  biasTo (2 ^ (ell + 1)) (pAt i) (lookup3aVal w3 i j k addr)

-- `conf.lookup3b[i, j, k]` — unloop3's FIRST pass, py:280. The un-multiplication, so the power
-- is `X⁻¹ = g_p^(-(l1·2^(j·w3)))`, computed as `g_p^((p-1) - e)` since `ord(g_p) = p-1`.
/-- The LOGICAL amount unloop3's PASS 1 adds — the UN-multiplication, power `X⁻¹`. -/
def lookup3bVal (w3 i j k addr : Nat) : Nat :=
  let p := pAt i
  let lHi := addr / 2 ^ w3
  let lLo := addr % 2 ^ w3
  let e0 := lHi * 2 ^ (j * w3) % (p - 1)
  let X := FormalRV.Shor.Program.Gidney2025Residue.powMod (gpAt i) ((p - 1 - e0) % (p - 1)) p
  lLo * 2 ^ (k * w3) % p * X % p

def lookup3b (w3 ell i j k addr : Nat) : Nat :=
  biasTo (2 ^ (ell + 1)) (pAt i) (lookup3bVal w3 i j k addr)

-- `conf.lookup4[i, j]` — loop4, py:239. The windowed restriction of
-- `Gidney2025Residue.cosetOf`'s fold: for each set residue bit, `((u <<< bit) % L % N) >>> t`
-- accumulated mod `M = N >>> t`, with `u = contribOf L p`. Biased against the circuit's `trunc`.
/-- The LOGICAL amount loop4 adds for window `j` at address `addr` — before biasing.
    py's `Q_acc -= table[Q_k]` with `table` defined so the net effect is adding this contribution. -/
def lookup4Val (w4 i j addr : Nat) : Nat :=
  let p := pAt i
  let LL := FormalRV.Shor.Program.Gidney2025Residue.L
  let NN := FormalRV.Shor.Program.Gidney2025Residue.N
  let tt := FormalRV.Shor.Program.Gidney2025Residue.t
  let M := NN >>> tt
  let u := FormalRV.Shor.Program.Gidney2025Residue.contribOf LL p
  (List.range w4).foldl
    (fun acc b => if addr.testBit b then (acc + ((((u <<< (j * w4 + b)) % LL % NN) >>> tt) % M)) % M
                  else acc) 0

def lookup4 (w4 f trunc i j addr : Nat) : Nat :=
  biasTo (2 ^ (f + 1)) trunc (lookup4Val w4 i j addr)

/-- `table2 = trunc - table` (py:236), the conditional comparison's operand. -/
def lookup4b (w4 f trunc i j addr : Nat) : Nat :=
  biasTo (2 ^ (f + 1)) trunc ((trunc - lookup4Val w4 i j addr % trunc) % trunc)

/-- The address width of the band `z` falls in. -/
def addrWidthAt (w1 w3 w4 W1 W3a W3b W4 z : Nat) : Nat :=
  let r := z % primeStride w1 w3 w4 W1 W3a W3b W4
  if r < offL3c w1 w3 W1 then w1
  else if r < offL4 w1 w3 w4 W1 W3a W3b then 2 * w3 else w4

/-- **The logical tables**, indexed as py indexes them. Dispatch is by the §1b offsets — the SAME expressions the
    circuit uses — so the circuit and the data cannot disagree about which row is which. -/
def logicalAt (nP mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc : Nat) : Nat → Nat := fun z =>
  let stride := primeStride w1 w3 w4 W1 W3a W3b W4
  let i := z / stride
  let r := z % stride
  if r < offL3c w1 w3 W1 then
    lookup1 nP mx D w1 i (r / cube w1) (r % cube w1)
  else if r < offL3a w1 w3 W1 then
    lookup3c ell i ((r - offL3c w1 w3 W1) % cube (2 * w3))
  else if r < offL3b w1 w3 W1 W3a W3b then
    let s := r - offL3a w1 w3 W1
    let blk := s / cube (2 * w3)
    lookup3a w3 ell i (blk / W3b) (blk % W3b) (s % cube (2 * w3))
  else if r < offL4 w1 w3 w4 W1 W3a W3b then
    -- ★★★★★ unloop3's band holds TWO FAMILIES, one per pass. Round `j` owns cubes
    -- `[j·2·W3b, j·2·W3b + 2·W3b)`; pass 1 takes the first `W3b`, pass 2 the second.
    --   PASS 1 (py:280, `lookup3b`): the UN-multiplication, power `X⁻¹`.
    --   PASS 2 (py:305, `lookup3a`): drives the helper to zero, so its net effect must be a
    --     SUBTRACT of `lookup3aVal`. Since the keystone ADDS what it is handed, the amount to
    --     hand it is `p - lookup3aVal`.
    -- ★ SETTLED BY SIMULATING py's ARITHMETIC, not by choosing the reading that made a check pass:
    -- with pass 2 as a SUBTRACT the helper ends at 0 in 24/24 cases; as an ADD, 0/24.
    let s := r - offL3b w1 w3 W1 W3a W3b
    let blk := s / cube (2 * w3)
    let step := blk / 2                      -- ★ two cubes per step
    let which := blk % 2                     -- 0 = subtract operand, 1 = comparison operand
    let j := step / (2 * W3b)
    let pass := (step % (2 * W3b)) / W3b
    let k := step % W3b
    let addr := s % cube (2 * w3)
    if which == 1 then
      -- py:292/318 `qpu.z(Q_helper[:-1] < table1[Q_l])` — a MAGNITUDE comparison against `table1`
      -- itself, so this slot holds the RAW amount, not a keystone-biased word.
      (if pass == 0 then lookup3bVal w3 i j k addr else lookup3aVal w3 i j k addr)
    else if pass == 0 then lookup3b w3 ell i j k addr
    else biasTo (2 ^ (ell + 1)) (pAt i)
           ((pAt i - lookup3aVal w3 i j k addr % pAt i) % pAt i)
  else
    let s := r - offL4 w1 w3 w4 W1 W3a W3b
    let blk := s / cube w4
    if blk % 2 == 0 then lookup4  w4 f trunc i (blk / 2) (s % cube w4)
                    else lookup4b w4 f trunc i (blk / 2) (s % cube w4)

/-- **The array the QROM actually reads.** ★ `lookupPP` emits `⊕_{S ⊆ addr} Tanf[base + S]` — the
    MÖBIUS transform of what it reads — so the array must hold the MÖBIUS PRE-IMAGE of the logical
    table. Möbius is an involution over GF(2), so that pre-image is the transform of the logical
    table itself.
    ⚠ Omitting this makes every lookup deliver the transform instead of the value; it is the
    difference between `gLoop1` accumulating the right words and the wrong ones. -/
def tableAt (nP mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc : Nat) : Nat → Nat := fun z =>
  let a := addrWidthAt w1 w3 w4 W1 W3a W3b W4 z
  let base := z - z % 2 ^ a
  let off := z % 2 ^ a
  (List.range (2 ^ a)).foldl
    (fun acc S =>
      if S &&& off == S then
        acc ^^^ logicalAt nP mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc (base + S)
      else acc) 0

/-! ### ★★★★★ THE PAPER'S EXOR-POLYNOMIAL TRANSFORM — `Tbar` STOPS BEING A FIXTURE

main.tex:1473, verbatim:

    Tbar = [[1,0],[1,1]]^⊗|H| · T · [[1,1],[0,1]]^⊗|L|   (mod 2)

and main.tex:1477 gives what it is for:

    Phaseup_T = ∏_l ∏_h CZ(H*_h, L*_l)^{Tbar[h][l]}

`[[1,0],[1,1]]^⊗|H|` has entry `(h, h') = [h' ⊆ h]` and `[[1,1],[0,1]]^⊗|L|` has
`(l', l) = [l' ⊆ l]`, so the product is the DOUBLE GF(2) ZETA TRANSFORM

    Tbar[h][l] = ⊕_{h' ⊆ h} ⊕_{l' ⊆ l} T[h'][l']

— structurally the same transform `tableAt` already applies to the lookup data, one index instead
of two. Since `H*_h = ∏_{i∈h} H_i` is 1 exactly when `h ⊆ H`, the CZ network phases `|H,L⟩` by
`(-1)^(⊕_{h⊆H, l⊆L} Tbar[h][l])`, and zeta∘zeta = id over GF(2) collapses that to `(-1)^(T[H][L])`.
★ VALIDATED ON A STATEVECTOR BEFORE BEING WRITTEN HERE: 0 mismatches over |H|,|L| ∈ 1..3 against
random tables, worst amplitude deviation 0.0. §6d re-checks the identity on the EMITTED GATES.

⚠ WHAT THIS FIXES: `Tbar` was `phaseAt`, a pseudo-random fixture — so every masked-phase-flip
pattern in this file was arbitrary data in the right SHAPE. The gate COUNT was unaffected (the
flips are Clifford), which is exactly why no cost guard could see it. -/

/-- `Tbar[h][l] = ⊕_{h'⊆h, l'⊆l} T[h'][l']`, the transform of main.tex:1473. -/
def tbarBit (kL kH : Nat) (T : Nat → Nat → Nat) (h l : Nat) : Nat :=
  (List.range (2 ^ kH)).foldl
    (fun acc hp =>
      if hp &&& h == hp then
        acc ^^^ ((List.range (2 ^ kL)).foldl
          (fun t lp => if lp &&& l == lp then t ^^^ (T hp lp % 2) else t) 0)
      else acc) 0

/-- Packed the way `maskedPhaseFlips` reads it (`GidneyPrograms.lean:335-341`): the array entry at
    `l` holds bit `h` = `Tbar[h][l]`, and the gadget emits `CZ(ppLow+l, ppHigh+h)` for each set bit. -/
def tbarPack (kL kH : Nat) (T : Nat → Nat → Nat) (l : Nat) : Nat :=
  (List.range (2 ^ kH)).foldl
    (fun acc h => if tbarBit kL kH T h l == 1 then acc + 2 ^ h else acc) 0

/-- **The phase table the vents actually owe.** A lookup released in the X basis with outcome mask
    `m` leaves phase `(-1)^popcount(m &&& tab a)` on address `a` (Gidney2019 1905.07682:200-209),
    which is XOR-LINEAR in `m` — so it is a sum of STATIC per-output-bit tables selected by the
    classical outcome, exactly as `ge2021Unlookup` (GidneyPrograms.lean:574) already does it.
    Column `b` is `a ↦ bit b of tab a`; this is that column, EXOR-transformed and packed.
    ⚠ VALIDATED: XOR-linearity checked exhaustively over all outcome masks at W=4, 0 mismatches.

    ★★★ THE VENT INDEX SPACE. A vent needs `W` bands of `2^kL` entries per lookup cube, and `W`
    can EXCEED the cube's own `2^kH` slots (`ell+1 = 22 > 8` at loop3's widths), so the vent's
    phase data cannot live inside the `Tanf` cube. It gets its own space: the caller passes
    `tOff = (the §1b cube offset) · ventStride`, and band `b` sits at `+ b·2^kL`.
    ⚠ VALIDATED: 5520 entries over all five bands, 0 collisions, 0 round-trip decode failures;
    capacity `W·2^kL ≤ ventStride` holds at every band (largest is loop1's 256). -/
def ventStride : Nat := 4096


/-- The OUTPUT WIDTH of the lookup a vent pays for — how many bands it has. Dispatches on the same
    §1b bands as `addrWidthAt`: loop1 writes `Q_dlog` (`D` wires), loop3/unloop3 write `Q_helper`
    (`ell+1`), loop4 writes `Q_result` (`f+1`). -/
def ventWidthAt (w1 w3 w4 W1 W3a W3b W4 D ell f z : Nat) : Nat :=
  let r := z % primeStride w1 w3 w4 W1 W3a W3b W4
  if r < offL3c w1 w3 W1 then D
  else if r < offL4 w1 w3 w4 W1 W3a W3b then ell + 1 else f + 1

def ventTbar (nP mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc : Nat) : Nat → Nat := fun z =>
  let t := z / ventStride                   -- the §1b cube offset this vent pays for
  let rem := z % ventStride
  let a := addrWidthAt w1 w3 w4 W1 W3a W3b W4 t
  let kL := a / 2
  let kH := a - a / 2
  let b := rem / 2 ^ kL                     -- which output-wire column
  let l := rem % 2 ^ kL                     -- `maskedPhaseFlips` reads `tOff + mL`
  let base := t - t % 2 ^ a
  if b ≥ ventWidthAt w1 w3 w4 W1 W3a W3b W4 D ell f t then 0 else
  tbarPack kL kH
    (fun h lp =>
      -- column `b`: bit `b` of the logical table entry at address `(h, lp)` in this cube.
      -- ★ ALL `W` columns are emitted, band `b` under the measured outcome of output wire `b`
      -- (`ventPhaseup`, Gidney2025Vocab) — the vent is the paper's object, not one static band.
      (logicalAt nP mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc (base + h * 2 ^ kL + lp) >>> b) % 2) l

/-- ★ THE RETIRED FIXTURE. ⚠ NO LONGER BOUND TO `Tbar` — `ventTbar` (the paper's transform,
    main.tex:1473) is. Kept ONLY so §6d's negative control can show that this fixture FAILS the
    phaseup identity that the real transform satisfies; nothing else may reference it.
    THE PHASE TABLE, over THIS module's bands.
    ⚠ `Gidney2025Phaseup.tbarBanded` dispatches on `idx % 4096` using the DELETED
    `Gidney2025Full`'s `tbLoop4`/`tbUnloop3`/`tbCleanup`/`tbVent` layout, and takes fixed
    `(w1,w3,w4)`. Binding it here fed §1b's offsets to a reader that bands them differently AND at
    widths matching no environment — measured, an rsaD 6-bit phaseup emitted 4 CZs out of 64.
    ★ The deferred corrections are MEASUREMENT-determined (py:327
    `phase_corrections_for_mx(mx)`), so like `QftC` their VALUES cannot be static data; only the
    PATTERN DENSITY is a circuit property, and it is pinned by a guard. What must be right is that
    every index is read from the band the circuit addresses — hence a flat table over OUR offsets. -/
def phaseAt : Nat → Nat := fun z => (z * z * 11 + z * 7 + 3) % 65521

/-- The non-`Tanf` arrays: the phaseup table and the paper's fixtures. Replaces the retired
    module's `arrs`; each guard layers its own `Tanf` on top. -/
def baseArrs : ArrEnv :=
  -- ★★★★★ THE MODULI. py:176/269 pass `conf.periods[i]` to loop3/unloop3 and `p-1` to
  -- loop2/unloop2. Before 2026-07-28 `gOnePrime` passed `idx "Pmod" i` — which `paperArrs` binds
  -- to the LEFTOVER FIXTURE `[7,11,13,17]` (`Gidney2025Paper.lean:567`) — and `idx "Pm1" i`,
  -- which was bound in NO `ArrEnv` ANYWHERE, so `GExpr.eval`'s `.idx` arm returned 0
  -- (`GateLang.lean:65-68`) and loop2/unloop2 ran at modulus 0, i.e. as EXACT IDENTITIES.
  -- These two bindings are what make the driver's moduli agree with the lookup tables, which are
  -- built over `pAt i`. `find?` takes the FIRST match, so `Pmod` here shadows nothing and the
  -- fixture `Pf` is simply no longer referenced by this file.
  ("Pmod", pAt)
    :: ("Pm1", fun k => pAt k - 1)
    -- ★★★★★ THE PAPER'S TRANSFORM, not a fixture. `phaseAt` was pseudo-random data in the right
    -- SHAPE, so every masked phase flip in this file fired on arbitrary coefficients — invisible
    -- to every cost guard, because the flips are Clifford. See `ventTbar` / main.tex:1473.
    :: ("Tbar", ventTbar 2 (mxOf 12 2) 3 2 3 4 4 4 3 20 16 10 733)
    -- ⚠ `QftC` IS DELETED, not rebound. It was a Knuth hash standing in for the readout's
    -- rotation constants, and no binding could have been right: an adaptive angle is a
    -- function of the MEASUREMENT RECORD, which `GExpr.eval` cannot read. The readout now
    -- takes its constant from classical slots (`gradLoadC`), so this array has no reader.
    :: FormalRV.Shor.Program.Gidney2025Paper.paperArrs

/-! ## §2. The seven functions -/

/-- Value wire `k` of a stride-3 register based at `b`. -/
private def valAt (b k : GExpr) : GExpr := add b (add (mul n3 k) n1)

/-- **`min a b`, in the frozen index language.**  ⚠ `GExpr` has NO `min` constructor
    (`GateLang.lean:40-52`) and `GPred` has no `lt` (`:105-112`).  It needs neither: `GExpr.eval`
    returns `Nat` and `.sub` is TRUNCATED `Nat` subtraction (`GateLang.lean:60`), so
    `a - (a - b) = min a b` exactly.
    ★ This is what py's truncating slice needs, and being a pure index expression with NO branch it
    survives `substE`/`expand`/`instantiate`/`peval` — which an `ite` on a still-symbolic window
    index would not. -/
private def minE (a b : GExpr) : GExpr := sub a (sub a b)

def directGadgets : GadgetEnv :=
  [
    -- ════════════════════════════════════════════════════════════════════════════════
    -- def loop1(Q_dlog, conf, Q_exponent, i, vent) -> None:
    --     for j in range(conf.num_windows1):
    --         Q_k = Q_exponent[j * conf.window1 :][: conf.window1]
    --         table = conf.lookup1[i, j].venting_into(vent[j])
    --         Q_dlog += table[Q_k]
    -- ════════════════════════════════════════════════════════════════════════════════
    { name := "gLoop1"
    , params := ["W1","w1","m","D","expBase","dlogBase","addrBase","ppBase","tOff","cb"]
    , doc := "loop1: for j < W1, Q_dlog += lookup1[i,j][Q_exponent window j]"
    , body := forRange "j" n0 (v "W1")
        ( -- Q_k = Q_exponent[j*w1 :][: w1]   (contiguous, read-only ⇒ copy into the address reg)
          -- ★★★★★★ py:123's slice TRUNCATES at the end of the register, and main.tex:1035 makes
          -- that the NORMAL case: `W₁ = ⌈m/w₁⌉`, so the last window is SHORT whenever `w1 ∤ m`.
          -- At the paper's OWN n=2048 row (main.tex:1166: w1=6, m=1280) `6 ∤ 1280`, so
          -- `214·6 = 1284 > 1280`.  The address copy is `min w1 (m − j·w1)` wires, NOT `w1`.
          -- ⚠ WITHOUT THIS the last window copies DLOG wires into the address register, because
          -- `layoutD` places the dlog band immediately above the exponent (`dlogB := expB + m`).
          -- ★ `lookupPP` KEEPS its `w1` address width: the high address wires are clean scratch,
          -- so the row read is unchanged and the paper's uniform-`w₁` lookup cost row
          -- (main.tex:1053) is preserved EXACTLY — `cxCascade` is CNOT-only, 0 Toffoli.
          gc "cxCascade" [ minE (v "w1") (sub (v "m") (mul (v "j") (v "w1")))
                         , n1, add (v "expBase") (mul (v "j") (v "w1"))
                         , n1, v "addrBase" ]
          -- Q_dlog += table[Q_k]
          ⨾ gc "lookupPP" [ v "w1", v "D", v "addrBase", v "ppBase", v "dlogBase", n3
                          , add (v "tOff") (mul (v "j") (pow n2 (v "w1"))) ]
          ⨾ Circ.embed (v "dlogBase") (gc "gidneyAddNoCarry" [v "D", v "cb"])
          -- ★★★ py:124 `venting_into(vent[j])` — the lookup output register is uncomputed by
          -- MEASUREMENT, in the X BASIS (main.tex:1290), with the phase debt vented to be paid
          -- by `gApproxModexp`'s closing `phaseupPP`. `gidneyAddNoCarry` leaves the read
          -- register loaded, so this is its ONLY release.
          -- ⚠ Z-basis here would COLLAPSE THE ADDRESS: after a lookup the output is entangled
          -- with `Q_exponent` (GidneyPrograms.lean:1768-1772 calls exactly this fatal).
          ⨾ gc "mxDescending" [v "D", v "dlogBase", n3]
          -- ★ the uncopy must mirror the copy EXACTLY, same truncated width.
          ⨾ gc "cxCascade" [ minE (v "w1") (sub (v "m") (mul (v "j") (v "w1")))
                           , n1, add (v "expBase") (mul (v "j") (v "w1"))
                           , n1, v "addrBase" ] ) }

    -- ════════════════════════════════════════════════════════════════════════════════
    -- def loop2(Q_target, modulus, compressed_len) -> quint:
    --     n = len(Q_target)
    --     while n > compressed_len:
    --         n -= 1
    --         threshold = modulus << (n - compressed_len)
    --         Q_target[: n + 1] -= threshold
    --         Q_target[:n]      += Q_target[n].ghz_lookup(threshold)
    --     return Q_target[:n]
    --
    -- ⚠ TWO widths: the subtract is over `n+1` wires, the gated add-back over `n`.
    -- ⚠ `n` DESCENDS from `len(Q_target)` to `compressed_len`.
    -- ════════════════════════════════════════════════════════════════════════════════
  , { name := "gLoop2Step"
    , params := ["n","cl","modulus","dlogBase","cb"]
    , doc := "one long-division step at width n: subtract threshold ; gated add-back over n wires"
    , body :=
        -- Q_target[: n+1] -= threshold
        Circ.embed (v "dlogBase")
          (gc "addConstMeasured"
            [ add (v "n") n1
            , sub (pow n2 (add (v "n") n1))
                  (mul (v "modulus") (pow n2 (sub (v "n") (v "cl")))), v "cb" ])
        -- Q_target[:n] += Q_target[n].ghz_lookup(threshold)   ← gated on VALUE bit n, width n
        -- ⚠ `conditionalAddPNC` addresses a frame based at wire 0, so it MUST be embedded at
        -- `dlogBase`; un-embedded it writes wires 0,3,6,… — i.e. into `Q_exponent`. The flag is
        -- therefore RELATIVE (`3n+1` = value bit `n` of the embedded register).
        ⨾ Circ.embed (v "dlogBase")
            (gc "conditionalAddPNC"
              [ v "n", valAt n0 (v "n")
              , mul (v "modulus") (pow n2 (sub (v "n") (v "cl"))), v "cb" ]) }

  , { name := "gLoop2"
    , params := ["D","cl","modulus","dlogBase","cb"]
    , doc := "loop2: n descends from D to cl+1, one step each"
    , body := forRange "t" n0 (sub (v "D") (v "cl"))
                (gc "gLoop2Step"
                  [ sub (sub (v "D") n1) (v "t"), v "cl", v "modulus", v "dlogBase", v "cb" ]) }

    -- ════════════════════════════════════════════════════════════════════════════════
    -- def unloop2(Q_target, modulus, compressed_len) -> None:
    --     n = compressed_len
    --     while n < len(Q_target):
    --         threshold = modulus << (n - compressed_len)
    --         Q_target[:n]      -= Q_target[n].ghz_lookup(threshold)
    --         Q_target[: n + 1] += threshold
    --         n += 1
    --
    -- ⚠ `n` ASCENDS, and the two operations are the INVERSES in the OPPOSITE order.
    -- ⚠ This is NOT "loop2's step re-run in reverse order" — that was the previous file's error.
    -- ════════════════════════════════════════════════════════════════════════════════
  , { name := "gUnloop2Step"
    , params := ["n","cl","modulus","dlogBase","cb"]
    , doc := "one inverse long-division step: un-gated-add-back over n ; add threshold over n+1"
    , body :=
        -- Q_target[:n] -= Q_target[n].ghz_lookup(threshold)
        Circ.embed (v "dlogBase")
          (gc "conditionalAddPNC"
            [ v "n", valAt n0 (v "n")
            , sub (pow n2 (v "n")) (mul (v "modulus") (pow n2 (sub (v "n") (v "cl")))), v "cb" ])
        -- Q_target[: n+1] += threshold
        ⨾ Circ.embed (v "dlogBase")
            (gc "addConstMeasured"
              [ add (v "n") n1
              , mul (v "modulus") (pow n2 (sub (v "n") (v "cl"))), v "cb" ]) }

  , { name := "gUnloop2"
    , params := ["D","cl","modulus","dlogBase","cb"]
    , doc := "unloop2: n ASCENDS from cl to D-1"
    , body := forRange "t" n0 (sub (v "D") (v "cl"))
                (gc "gUnloop2Step"
                  [ add (v "cl") (v "t"), v "cl", v "modulus", v "dlogBase", v "cb" ]) }

    -- ════════════════════════════════════════════════════════════════════════════════
    -- def loop3(conf, Q_dlog, i, qpu) -> quint:
    --     Q_result = qpu.alloc_quint(length=modulus.bit_length() + 1)
    --     Q_helper = qpu.alloc_quint(length=modulus.bit_length() + 1)
    --     Q_l = Q_dlog[: conf.window3a * 2]
    --     Q_result ^= table[Q_l]                       # lookup3c, the startup
    --     for j in range(2, conf.num_windows3a):
    --         Q_l1 = Q_dlog[j * conf.window3a :][: conf.window3a]
    --         for k in range(conf.num_windows3b):
    --             Q_l0 = Q_result[k * conf.window3b :][: conf.window3b]
    --             Q_l  = (Q_l1 << conf.window3b) | Q_l0
    --             Q_helper -= conf.lookup3a[i, j, k][Q_l]
    --             Q_helper[:-1] += Q_helper[-1].ghz_lookup(modulus)
    --         Q_result, Q_helper = Q_helper, Q_result
    --     Q_helper.del_by_equal_to(0)
    --     return Q_result
    -- ════════════════════════════════════════════════════════════════════════════════
  , { name := "gLoop3Step"
    , params := ["w3","ell","modulus","dlogBase","resBase","addrBase","ppBase","helpBase","j","k","tOff","rslot","cb"]
    , doc := "Q_l = (Q_dlog window j) ++ (Q_result window k) ; Q_helper -= table[Q_l] ; add-back"
    , body :=
        -- Q_l1 = Q_dlog[j*w3 :][: w3]                → HIGH half of the address
        gc "cxCascade" [ v "w3", n3, valAt (v "dlogBase") (mul (v "j") (v "w3"))
                       , n1, add (v "addrBase") (v "w3") ]
        -- Q_l0 = Q_result[k*w3 :][: w3]              → LOW half
        ⨾ gc "cxCascade" [ v "w3", n3, valAt (v "resBase") (mul (v "k") (v "w3"))
                         , n1, v "addrBase" ]
        -- Q_helper -= table[Q_l] ; Q_helper[:-1] += Q_helper[-1].ghz_lookup(modulus)
        ⨾ gc "lookupPP" [ mul n2 (v "w3"), add (v "ell") n1, v "addrBase", v "ppBase"
                        , v "helpBase", n3, v "tOff" ]
        -- ★★★ THE RELEASE IS HOISTED OUT OF THE `embed` so its outcomes land on ABSOLUTE slots
        -- `helpBase + 3k` — which is what lets `unloop3`'s vent read them (py:202 pushes them,
        -- py:321 pays them). Inside the `embed` they would land on slots `3k`, the same low slots
        -- every other embedded adder overwrites. See `gidneyModAddSub`/`gidneyModAddBack`.
        ⨾ Circ.embed (v "helpBase") (gc "gidneyModAddSub" [v "ell", v "cb"])
        ⨾ gc "mxDescending" [add (v "ell") n1, v "helpBase", n3]
        -- ★★★★★★ py:201-202: the wrap bit is measured AND PUSHED, to be popped by unloop3 pass 2
        -- (py:305).  It therefore goes to the ABSOLUTE classical slot `rslot`, not to `Circ.mz`'s
        -- wire-derived slot `3(ell+1)+2` which every later embedded adder overwrites (§6/P6b).
        ⨾ Circ.embed (v "helpBase")
            (gc "gidneyModAddBackRec" [v "ell", v "modulus", v "rslot", v "cb"])
        -- uncopy the address
        ⨾ gc "cxCascade" [ v "w3", n3, valAt (v "resBase") (mul (v "k") (v "w3"))
                         , n1, v "addrBase" ]
        ⨾ gc "cxCascade" [ v "w3", n3, valAt (v "dlogBase") (mul (v "j") (v "w3"))
                         , n1, add (v "addrBase") (v "w3") ] }

  , { name := "gLoop3"
    , params := ["w3","W3a","W3b","ell","modulus","dlogBase","resBase","addrBase","ppBase","helpBase","tOff","recBase","cb"]
    , doc := "loop3: startup lookup3c ; rounds j = 2 .. W3a-1, each W3b steps then a swap"
    , body :=
        -- Q_l = Q_dlog[: window3a*2] ; Q_result ^= lookup3c[i][Q_l]
        gc "cxCascade" [mul n2 (v "w3"), n3, valAt (v "dlogBase") n0, n1, v "addrBase"]
        ⨾ gc "lookupPP" [ mul n2 (v "w3"), add (v "ell") n1, v "addrBase", v "ppBase"
                        -- ⚠ writes Q_result's VALUE wires: base `resBase+1`, stride 3.
                        , add (v "resBase") n1, n3, v "tOff" ]
        ⨾ gc "cxCascade" [mul n2 (v "w3"), n3, valAt (v "dlogBase") n0, n1, v "addrBase"]
        -- for j in range(2, num_windows3a)
        ⨾ forRange "j" n2 (v "W3a")
            ( forRange "k" n0 (v "W3b")
                (gc "gLoop3Step"
                  [ v "w3", v "ell", v "modulus", v "dlogBase", v "resBase", v "addrBase"
                  , v "ppBase", v "helpBase", v "j", v "k"
                  , add (add (v "tOff") (pow n2 (mul n2 (v "w3"))))
                        (mul (add (mul (v "j") (v "W3b")) (v "k"))
                             (pow n2 (mul n2 (v "w3"))))
                  -- ★ this step's record slot: `j` runs from 2, so `j-2` indexes the band.
                  , add (v "recBase") (add (mul (sub (v "j") n2) (v "W3b")) (v "k"))
                  , v "cb" ])
              -- Q_result, Q_helper = Q_helper, Q_result
              ⨾ gc "accYSwapG"
                  [ add (v "ell") n1, add (v "resBase") n1, n3, add (v "helpBase") n1, n3 ]
              -- ★★★★★ py:205-206, WHICH THIS FILE PREVIOUSLY DROPPED:
              --     # Defer `del Q_helper := Q_residue * X^-1 % N` to `unloop3`
              --     qpu.push_uncompute_info(Q_helper.mx_rz())
              -- main.tex:1289-1290 defines it: "Measurement based uncomputations begin with a call
              -- to qpu.mx_rz … these methods measure the qubit in the X basis then either CLEAR THE
              -- QUBIT TO |0⟩ or deallocate it."
              -- So the swapped-out register is CLEARED EVERY ROUND — there is no stale helper, and
              -- `lookup3a` is the plain windowed multiply. Omitting this line is what made the
              -- helper look like it carried the previous product.
              -- ⚠ Toffoli-free: `mz` is measure + classical fixup.
              ⨾ gc "mxDescending" [add (v "ell") n1, add (v "helpBase") n1, n3] )
        -- Q_helper.del_by_equal_to(0)
        -- ⚠ NOT `mx_rz`. py:209 `del_by_equal_to(0)` DEALLOCATES a register already ASSERTED
        -- to be zero; nothing is entangled with it, so the Z-basis form is the faithful one.
        -- The distinction is the whole point of §6b: three of the eleven measurement sites in
        -- this file are `del_by_equal_to`, and making THOSE X-basis would be just as wrong.
        ⨾ gc "mzDescending" [add (v "ell") n1, add (v "helpBase") n1, n3, v "cb"] }

    -- ════════════════════════════════════════════════════════════════════════════════
    -- def loop4(conf, Q_residue, Q_acc, i, qpu) -> None:
    --     trunc = conf.truncated_modulus
    --     for j in range(conf.num_windows4):
    --         Q_k = Q_residue[j * conf.window4 :][: conf.window4]
    --         table = conf.lookup4[i, j].venting_into_new_table()
    --         table2 = trunc - table
    --         Q_acc -= table[Q_k]
    --         Q_acc[:-1] += Q_acc[-1].ghz_lookup(trunc)
    --         if Q_acc[-1].mx_rz():
    --             qpu.z(Q_acc[:-1] >= table2[Q_k])
    --         qpu.z(table.vent[Q_k])
    -- ════════════════════════════════════════════════════════════════════════════════
  , { name := "gLoop4Step"
    , params := ["w4","f","trunc","resBase","accBase","addrBase","ppBase","j","tOff","cb"]
    , doc := "one loop4 window: subtract ; gated add-back ; conditional comparison ; vent"
    , body :=
        -- Q_k = Q_residue[j*w4 :][: w4]
        gc "cxCascade" [ v "w4", n3, valAt (v "resBase") (mul (v "j") (v "w4"))
                       , n1, v "addrBase" ]
        -- Q_acc -= table[Q_k] ; Q_acc[:-1] += Q_acc[-1].ghz_lookup(trunc)
        ⨾ gc "lookupPP" [ v "w4", add (v "f") n1, v "addrBase", v "ppBase", v "accBase", n3
                        , v "tOff" ]
        -- ★ release hoisted out of the `embed`: outcomes on absolute slots `accBase + 3k`
        ⨾ Circ.embed (v "accBase") (gc "gidneyModAddSub" [v "f", v "cb"])
        ⨾ gc "mxDescending" [add (v "f") n1, v "accBase", n3]
        ⨾ Circ.embed (v "accBase") (gc "gidneyModAddBack" [v "f", v "trunc", v "cb"])
        -- if Q_acc[-1].mx_rz(): qpu.z(Q_acc[:-1] >= table2[Q_k])
        -- ⚠ the classical slot is written by the keystone's closing `mz` at the FLAG WIRE.
        --   `Circ.cif` indexes classical slots, and `runAt` does NOT shift them through `embed`
        --   while `flatC` DOES — so this index is stated in ABSOLUTE terms, matching `runAt`.
        ⨾ Circ.cif (add (mul n3 (add (v "f") n1)) n2)
            ( gc "lookupPP" [ v "w4", add (v "f") n1, v "addrBase", v "ppBase", v "accBase", n3
                            , add (v "tOff") (pow n2 (v "w4")) ]
              ⨾ Circ.embed (v "accBase") (gc "gidneyCompare" [add (v "f") n1, v "cb"])
              -- ★ `gidneyCompare` releases only its carries and flag, so THIS is the sole
              -- release of `table2[Q_k]` — the paper's 0.5 lookup. X-basis (`mx_rz`).
              ⨾ gc "mxDescending" [add (v "f") n1, v "accBase", n3] )
        -- qpu.z(table.vent[Q_k])
        -- qpu.z(table.vent[Q_k]) — W bands, band b under the measured outcome of output wire b
        ⨾ gc "ventPhaseup" [ v "w4", add (v "f") n1, v "addrBase", v "ppBase"
                           , add (v "ppBase") (pow n2 (div (v "w4") n2))
                           , mul (v "tOff") (lit 4096), v "accBase", n3 ]
        ⨾ gc "cxCascade" [ v "w4", n3, valAt (v "resBase") (mul (v "j") (v "w4"))
                         , n1, v "addrBase" ] }

  , { name := "gLoop4"
    , params := ["w4","W4","f","trunc","resBase","accBase","addrBase","ppBase","tOff","cb"]
    , doc := "loop4: for j < W4, one window step each"
    , body := forRange "j" n0 (v "W4")
                (gc "gLoop4Step"
                  [ v "w4", v "f", v "trunc", v "resBase", v "accBase", v "addrBase", v "ppBase"
                  , v "j", add (v "tOff") (mul (v "j") (mul n2 (pow n2 (v "w4")))), v "cb" ]) }

    -- ═══════════════════════════════════════════════════════════════════════════════
    -- def unloop3(Q_unresult, Q_dlog, i, conf, qpu) -> None:
    --     Q_helper = qpu.alloc_quint(length=modulus.bit_length() + 1)
    --     for j in range(2, conf.num_windows3a)[::-1]:
    --         Q_l0 = Q_dlog[j * conf.window3a :][: conf.window3a]
    --         for k in range(conf.num_windows3b)[::-1]:                    # PASS 1: lookup3b
    --             Q_l1 = Q_unresult[k * conf.window3b :][: conf.window3b]
    --             Q_l = (Q_l0 << conf.window3b) | Q_l1
    --             table1 = conf.lookup3b[i, j, k].venting_into_new_table()
    --             Q_helper -= (modulus - table1)[Q_l]
    --             Q_helper[:-1] += Q_helper[-1].ghz_lookup(modulus)
    --             not_phase_wrap = Q_helper[-1].mx_rz()
    --             if not_phase_wrap: qpu.z(Q_helper[:-1] < table1[Q_l])
    --             qpu.z(table1.vent[Q_l])
    --         Q_unresult, Q_helper = Q_helper, Q_unresult
    --         for k in range(conf.num_windows3b)[::-1]:                    # PASS 2: lookup3a
    --             ... same shape, phase_table popped from the vent ...
    --     Q_helper.del_by_equal_to(0)
    --     mx = Q_unresult.del_measure_x()
    --     qpu.z(vent[Q_dlog[: conf.window3a * 2]])
    --
    -- ⚠ TWO passes per round; the round index DESCENDS from W3a-1 to 2 (`range(2, W3a)[::-1]`).
    -- ⚠ Each step does strictly more than loop3's: a conditional COMPARISON against a SECOND
    --   table read (`table1[Q_l]`) and a vent PHASE LOOKUP.
    -- ═══════════════════════════════════════════════════════════════════════════════
  , { name := "gUnloop3Step"
    , params := ["w3","ell","modulus","dlogBase","resBase","addrBase","ppBase","helpBase","j","k","tOff","ventOff","rslot","xslot","cb"]
      -- ★ `tOff` = this step's OWN table cube (subtract + comparison operands).
      -- ★ `ventOff` = the cube whose deferred phase this step's `phaseupPP` pays. NOT always
      --   `tOff`: pass 1 makes a FRESH vent, pass 2 pops LOOP3's. The caller decides.
    , doc := "one unloop3 step: subtract ; add-back ; conditional compare vs a 2nd read ; vent"
    , body :=
        -- Q_l = (Q_dlog window j) ++ (Q_unresult window k)  — dlog HIGH, result LOW, as in loop3
        gc "cxCascade" [ v "w3", n3, valAt (v "dlogBase") (mul (v "j") (v "w3"))
                       , n1, add (v "addrBase") (v "w3") ]
        ⨾ gc "cxCascade" [ v "w3", n3, valAt (v "resBase") (mul (v "k") (v "w3"))
                         , n1, v "addrBase" ]
        -- Q_helper -= (modulus - table1)[Q_l] ; Q_helper[:-1] += ghz_lookup(modulus)
        ⨾ gc "lookupPP" [ mul n2 (v "w3"), add (v "ell") n1, v "addrBase", v "ppBase"
                         , v "helpBase", n3, v "tOff" ]
        -- ★ release hoisted out of the `embed`: outcomes on absolute slots `helpBase + 3k`
        ⨾ Circ.embed (v "helpBase") (gc "gidneyModAddSub" [v "ell", v "cb"])
        ⨾ gc "mxDescending" [add (v "ell") n1, v "helpBase", n3]
        ⨾ Circ.embed (v "helpBase") (gc "gidneyModAddBack" [v "ell", v "modulus", v "cb"])
        -- if not_phase_wrap: qpu.z(Q_helper[:-1] < table1[Q_l])
        -- ★ the comparison reads a SECOND TABLE. That read is the paper's 0.5 lookup.
        -- ⚠⚠⚠ KNOWN DIVERGENCE, MEASURED AND PINNED — §6/P6. This is py:290, pass 1's guard.
        --   PASS 2's guard is py:316 `if phase_wrap ^ not_phase_wrap:`, and `gUnloop3` calls this
        --   SAME gadget for both passes, so the XOR is ABSENT. It is not merely untranscribed:
        --   `phase_wrap` is written by `gidneyModAddBack`'s closing `mz` to slot `3(ell+1)+2`, and
        --   `Circ.embed` does not shift classical slots, so every caller writes that ONE slot —
        --   `(W3a-2)·W3b` times in `gLoop3` and `4·(W3a-2)·W3b` more in `gUnloop3` (P6a/P6b).
        --   Bracketing this `cif` with a read of that slot would XOR `not_phase_wrap` with itself
        --   and yield an ALWAYS-FALSE guard — the correction deleted. A faithful py:316 needs
        --   `(W3a-2)·W3b` fresh record slots surviving loop3 → unloop3, i.e. a LAYOUT change.
        -- ★★★★★★ py:290 (pass 1) `if not_phase_wrap:` and py:316 (pass 2)
        --   `if phase_wrap ^ not_phase_wrap:` — ONE gadget serves BOTH.
        -- ★ The flag wire `helpBase + 3(ell+1)+2` is |0⟩ here: `gidneyModAddBackRec` ends
        --   `H q ⨾ measure ⨾ cif (X q)`, so the wire is reset.  It is free scratch for the XOR.
        -- ★ PASS 1 is passed an `rslot` NOTHING EVER WRITES, and `rd` on an unwritten slot is
        --   `false` (`GateLang.lean:861`), so the XOR degenerates to `npw ⊕ 0 = npw` — exactly
        --   py:290.  PASS 2 is passed LOOP3's recorded slot, giving the genuine py:316 guard.
        -- ⚠ THIS IS NOT P6b's SELF-XOR.  The two inputs are DIFFERENT slots: `3(ell+1)+2` (this
        --   step's own `not_phase_wrap`) and the absolute `rslot` (loop3's `phase_wrap`).  XOR-ing
        --   the wire-derived slot with ITSELF is what would be identically false, and is precisely
        --   what the record band avoids.
        ⨾ Circ.cif (add (mul n3 (add (v "ell") n1)) n2)
            (Circ.X (add (v "helpBase") (add (mul n3 (add (v "ell") n1)) n2)))
        ⨾ Circ.cif (v "rslot")
            (Circ.X (add (v "helpBase") (add (mul n3 (add (v "ell") n1)) n2)))
        ⨾ Circ.measure (add (v "helpBase") (add (mul n3 (add (v "ell") n1)) n2)) (v "xslot")
        ⨾ Circ.cif (v "xslot")
            (Circ.X (add (v "helpBase") (add (mul n3 (add (v "ell") n1)) n2)))
        ⨾ Circ.cif (v "xslot")
            ( gc "lookupPP" [ mul n2 (v "w3"), add (v "ell") n1, v "addrBase", v "ppBase"
                            , v "helpBase", n3, add (v "tOff") (pow n2 (mul n2 (v "w3"))) ]
              ⨾ Circ.embed (v "helpBase") (gc "gidneyCompare" [add (v "ell") n1, v "cb"])
              -- ★ sole release of the comparison's `table1[Q_l]` read. X-basis.
              ⨾ gc "mxDescending" [add (v "ell") n1, v "helpBase", n3] )
        -- qpu.z(table1.vent[Q_l])
          -- ★ the VENT slot is NOT always this pass's own band:
          --   PASS 1 (py:280/295) makes a FRESH vent on unloop3's `lookup3b` ⇒ its own cube.
          --   PASS 2 (py:305/321) uses `phase_table`, POPPED off the stack — pushed by LOOP3 at
          --     py:202 — so it reads LOOP3's `lookup3a` cube, not unloop3's.
          -- The caller supplies it as `ventOff`.
        ⨾ gc "ventPhaseup" [ mul n2 (v "w3"), add (v "ell") n1, v "addrBase", v "ppBase"
                           , add (v "ppBase") (pow n2 (v "w3"))
                           , mul (v "ventOff") (lit 4096), v "helpBase", n3 ]
        ⨾ gc "cxCascade" [ v "w3", n3, valAt (v "resBase") (mul (v "k") (v "w3"))
                         , n1, v "addrBase" ]
        ⨾ gc "cxCascade" [ v "w3", n3, valAt (v "dlogBase") (mul (v "j") (v "w3"))
                         , n1, add (v "addrBase") (v "w3") ] }

  , { name := "gUnloop3"
    , params := ["w3","W3a","W3b","ell","modulus","dlogBase","resBase","addrBase","ppBase","helpBase","tOff","ventC","ventA","recBase","cb"]
    , doc := "unloop3: rounds j = W3a-1 .. 2 DESCENDING, two k-reversed passes each"
    , body :=
        -- for j in range(2, W3a)[::-1]  — `t` runs W3a-3 .. 0, so `j = t + 2` runs W3a-1 .. 2.
        -- ⚠ `Circ.forRangeDown v hi` iterates hi-1 DOWN TO 0 and has no lower bound, so the
        --   reindex is mandatory; iterating to 0 would run rounds loop3 never ran.
        Circ.forRangeDown "t" (sub (v "W3a") n2)
          ( -- PASS 1 (lookup3b), k reversed
            Circ.forRangeDown "k" (v "W3b")
              (gc "gUnloop3Step"
                [ v "w3", v "ell", v "modulus", v "dlogBase", v "resBase", v "addrBase"
                , v "ppBase", v "helpBase", add (v "t") n2, v "k"
                -- ★ each step owns TWO cubes (subtract operand, comparison operand), so the
                -- step index is scaled by 2. Round `j`, pass 0, step `k`.
                , add (v "tOff")
                      (mul (mul n2 (add (mul (add (v "t") n2) (mul n2 (v "W3b"))) (v "k")))
                           (pow n2 (mul n2 (v "w3"))))
                -- PASS 1 vents on its OWN fresh `lookup3b` table (py:280 `venting_into`)
                , add (v "tOff")
                      (mul (mul n2 (add (mul (add (v "t") n2) (mul n2 (v "W3b"))) (v "k")))
                           (pow n2 (mul n2 (v "w3"))))
                -- ★ PASS 1 (py:290) has NO `phase_wrap` to XOR against.  This slot is one past the
                --   end of the record band, so NOTHING EVER WRITES IT, and `rd` on an unwritten
                --   slot is `false` — the XOR degenerates to `npw ⊕ 0 = npw`, exactly py:290.
                , add (v "recBase") (mul (sub (v "W3a") n2) (v "W3b"))
                , add (add (v "recBase") (mul (sub (v "W3a") n2) (v "W3b"))) n1
                , v "cb" ])
            -- ★ py:297-298, previously omitted:
            --     phase_mask_from_helper_during_compute = qpu.pop_uncompute_info()
            --     qpu.cz(Q_helper, phase_mask_from_helper_during_compute)
            -- PAYS the phase debt loop3 deferred when it measured the helper out (py:206). It
            -- fires exactly where unloop3's helper again holds `P_{j-1}` — the value that was
            -- measured. XOR-linear in the outcomes ⇒ one classically-controlled phase per wire.
            -- Toffoli-free, like every phase correction in this algorithm.
            -- ⚠⚠⚠ OFF BY ONE WIRE UNTIL 2026-07-28, AND THE GUARD BELOW CERTIFIED IT ANYWAY.
            -- This passed `helpBase` for BOTH the mask base and the target base — the stride-3
            -- ADDEND band. But `Q_helper`'s qubits are the VALUE band `helpBase+3b+1`, and the
            -- measurement this vent pays for (py:207 `push_uncompute_info(Q_helper.mx_rz())`) is
            -- emitted at `helpBase+1` too. So every control read a slot nothing writes and every
            -- `Z` landed on a wire that is |0…0⟩ at that instant: an EXACT IDENTITY, the very
            -- defect §6/P1 was written to catch, reintroduced one wire over.
            -- ★ §6/P1's oracle is now `gLoop3`'s OWN emitted measurement slots, not a restatement
            -- of these arguments — which is what let the old form certify itself.
            ⨾ gc "ventCorrectAt"
                [ add (v "helpBase") n1, n3, add (v "ell") n1, add (v "helpBase") n1, n3 ]
            -- Q_unresult, Q_helper = Q_helper, Q_unresult
            ⨾ gc "accYSwapG"
                [ add (v "ell") n1, add (v "resBase") n1, n3, add (v "helpBase") n1, n3 ]
            -- PASS 2 (lookup3a), k reversed
            ⨾ Circ.forRangeDown "k" (v "W3b")
                (gc "gUnloop3Step"
                  [ v "w3", v "ell", v "modulus", v "dlogBase", v "resBase", v "addrBase"
                  , v "ppBase", v "helpBase", add (v "t") n2, v "k"
                  -- pass 2 sits `W3b` STEPS after pass 1 of the same round; two cubes per step
                  , add (v "tOff")
                        (mul (mul n2 (add (add (mul (add (v "t") n2) (mul n2 (v "W3b"))) (v "W3b"))
                                          (v "k")))
                             (pow n2 (mul n2 (v "w3"))))
                  -- ★ PASS 2 does NOT vent on its own band. py:305-306
                  --     phase_wrap, phase_table = qpu.pop_uncompute_info()
                  --     table1 = conf.lookup3a[i, j, k].venting_into(phase_table)
                  -- pops the table LOOP3 pushed at py:202, so the vent slot is LOOP3's
                  -- `lookup3a` cube for the SAME (j,k) — mirroring `gLoop3`'s own step algebra
                  -- `ventA + (1 + j·W3b + k)·cube`. The stack is LIFO and unloop3 runs `j` and
                  -- `k` both descending, so round `j` step `k` pops loop3's round `j` step `k`.
                  , add (add (v "ventA") (pow n2 (mul n2 (v "w3"))))
                        (mul (add (mul (add (v "t") n2) (v "W3b")) (v "k"))
                             (pow n2 (mul n2 (v "w3"))))
                  -- ★★★★★ py:305's POP.  `j = t+2`, so `j-2 = t`: this reads LOOP3's `phase_wrap`
                  --   for the SAME (j,k), matching the LIFO order (both loops descend).
                  , add (v "recBase") (add (mul (v "t") (v "W3b")) (v "k"))
                  , add (add (v "recBase") (mul (sub (v "W3a") n2) (v "W3b"))) n1
                  , v "cb" ]) )
        -- Q_helper.del_by_equal_to(0)   — ASSERTED zero, so Z-basis is the faithful form
        ⨾ gc "mzDescending" [add (v "ell") n1, add (v "helpBase") n1, n3, v "cb"]
        -- mx = Q_unresult.del_measure_x()
        -- ★★★ py:325 is `del_measure_x`, and py:326-329 CONSUMES its outcome:
        --     vent ^= conf.lookup3c[i].phase_corrections_for_mx(mx)
        -- so this is the one site whose X-basis nature the NEXT LINE depends on — a Z-basis
        -- measurement here would collapse `Q_dlog`, which the `phaseupPP` below then reads.
        ⨾ gc "mxDescending" [add (v "ell") n1, add (v "resBase") n1, n3]
        -- qpu.z(vent[Q_dlog[: window3a*2]])
        ⨾ gc "cxCascade" [mul n2 (v "w3"), n3, valAt (v "dlogBase") n0, n1, v "addrBase"]
          -- ★ py:326-329 POPS loop3's STARTUP vent, so this pays `lookup3c`'s debt, not this
          -- function's own `lookup3b` band. ⚠ The `ventC` parameter existed for this and was
          -- NEVER REFERENCED — an UNUSED param, invisible to a `freeVars ⊆ params` scope check.
          -- ★★★★★ FIXED 2026-07-29 — MASK BASE WAS OFF BY ONE, so this vent read slots NOTHING
          -- WRITES and was an EXACT IDENTITY.  The release directly above (`:1143`) is
          -- `mxDescending [ell+1, resBase+1, 3]`, which writes classical slots `resBase+1+3b`
          -- (`mz`'s slot index IS its wire index, `GateLang.lean:209`); `mBase` was `resBase`, i.e.
          -- slots `resBase+3b` — the ADDEND band, which no gadget in this file ever measures.
          -- `rd` on an unwritten slot is `false` (`GateLang.lean:861`), so every `Circ.cif` in
          -- `ventPhaseup` skipped and the whole correction was a no-op.
          -- ⚠ The two bands are RESIDUE-DISJOINT at stride 3, so no aliasing could rescue it and no
          -- membership- or span-based check could see it — it needed a last-writer argument.
          -- Certified in the adapter: `ProgramAdapters/Gidney2025/Program/Layout.lean`
          -- §13 `cleanup_vent_is_an_identity`, from `Spec.ventCleanup` (site 4 of the vent census).
        ⨾ gc "ventPhaseup" [ mul n2 (v "w3"), add (v "ell") n1, v "addrBase", v "ppBase"
                           , add (v "ppBase") (pow n2 (v "w3"))
                           , mul (v "ventC") (lit 4096), add (v "resBase") n1, n3 ]
        ⨾ gc "cxCascade" [mul n2 (v "w3"), n3, valAt (v "dlogBase") n0, n1, v "addrBase"] }

    -- ═══════════════════════════════════════════════════════════════════════════════
    -- THE READOUT. `detailed_example_code.py` stops at `return Q_result` — the frequency-basis
    -- measurement is in the PAPER, not the shipped code, so this section transcribes main.tex.
    --
    -- main.tex:1598: "the deferred measurement principle can be used to merge the quadratically
    -- many controlled phase gates that normally appear in a QFT circuit into $n-1$ phase gates
    -- with adaptively determined phase angles"; restated :1615 as "the $n-1$ rotations done by
    -- the frequency basis measurement".
    -- main.tex:1600/:1610: each of those is PHASE KICKBACK from a controlled addition of a
    -- classical constant into a `g`-qubit PHASE GRADIENT state — ordinary reversible arithmetic.
    -- main.tex:1659-1661: gridsynth is used ONCE ever, preparing the gradient's first 11 qubits
    -- with 159 T gates; the rest are `|+⟩`.
    --
    -- ⚠ NO QUBIT RECYCLING. main.tex:152 verbatim: "their method is incompatible with 'qubit
    -- recycling', reviving an old bottleneck on the number of INPUT qubits." That is exactly why
    -- the algorithm needs Ekerå–Håstad's `(0.5+ε)n` input qubits. Recycling here would be the
    -- UNFAITHFUL choice, not an optimisation.
    -- ═══════════════════════════════════════════════════════════════════════════════
    -- ★★★★★ THE ADAPTIVE ANGLE, DERIVED — and why no `ArrEnv` could ever have supplied it.
    --
    -- The retired body read `idx "QftC" k`, a Knuth hash of the STAGE INDEX. That has the wrong
    -- ARITY for the job: main.tex:1598's angles are "adaptively determined", i.e. functions of the
    -- MEASUREMENT RECORD, and `GExpr.eval` is pure over `(VarEnv, ArrEnv)` with no classical-slot
    -- reader. No instantiation of `QftC` — none — can express an adaptive angle. `QftC` is gone.
    --
    -- ★ THE FIX IS NOT A NEW `Circ` CONSTRUCTOR. A "add the classical register at `src` into the
    -- quantum register at `dst`" node was the obvious candidate, but the language ALREADY has the
    -- only piece that is missing: `Circ.cif c (CX q t)` is "XOR `q` into `t` if classical bit `c`",
    -- and a controlled constant-addition is exactly a masked load whose mask is read bit by bit.
    -- Replacing a `GExpr` masked-load constant with a CLASSICAL SLOT per bit turns the
    -- compile-time constant into a run-time one, at identical cost, with `GExpr`, `Circ`, `runAt`,
    -- `cost?`, `flatC` and eighteen other total matches left untouched. That is why this cut was
    -- taken and the constructor was not.
    --
    -- ★ THE ANGLE, in full, so the wire indices below are checkable rather than asserted.
    -- Semi-classical IQFT on `w` qubits, measured from the top (`k = w-1` down to `0`): the
    -- correction on qubit `j` before its `H` is, in TURNS,
    --       θ_j = − Σ_{i>j} m_i · 2^{−(i−j+1)}                                       (Griffiths–Niu)
    -- and main.tex:1610 says a constant `C` added into a `g`-qubit gradient phases the control by
    -- `−C/2^g` turns. Substituting `d := i − j` and matching coefficients,
    --       C_j = Σ_{d≥1} m_{j+d} · 2^{g−d−1}.
    -- So: bit `g−d−1` of the constant is the outcome of qubit `j+d`, for `d = 1 … min(g−1, w−1−j)`.
    -- The `min` IS the approximate QFT (main.tex:1675 "The phase gradient state can be truncated"):
    -- terms finer than `2^{−g}` fall off the bottom of the gradient and are dropped.
    --
    -- ★ NO `ArrEnv`, NO TABLE, NO HASH. Every operand above is either a loop index or a classical
    -- slot the circuit itself measured. `Circ.arrSyms` of the whole readout is `[]`.
  , { name := "gGradientPrep", params := ["g","gradBase"]
    , doc := "|GRAD_g⟩ = ⊗_k Z^(2^-k)|+⟩ (main.tex:1604) on the adder's TARGET wires"
      -- ★ main.tex:1659-1661: gridsynth runs ONCE ever, on the gradient's first 11 qubits
      -- (159 T total); the rest are |+⟩. ⚠ The retired body was a T-COUNT STUB: its loop
      -- variable was unused, so all 159 `Rz` landed on `gradBase` itself and no wire past the
      -- first carried an angle. The angles are what MAKE it a gradient.
      -- ⚠⚠ AND THE FRAME WAS WRONG TOO. The retired body put the gradient on `gradBase + 3i` —
      -- the Gidney frame's READ/ADDEND wires, which the masked constant load then OVERWRITES with
      -- constant. main.tex:1610 has the gradient as the register being ADDED INTO, i.e. the
      -- adder's TARGET, which `RippleCarryAdderDef` places at `+3i+1` (addend `+3i`, carry
      -- `+3i+2`). So the state is prepared at `gradBase + 3i + 1` and the constant loaded at
      -- `gradBase + 3i`. On the old wires the kickback added a constant to |0…0⟩ and phased
      -- nothing — invisible to `runOn` (no amplitudes) and to every cost guard (same gate count).
      -- ★★★★★ THE ANGLE INDEX, DERIVED — it was `i+1`, which is wrong at both ends and never
      -- mentions `g` at all, so the emitted ladder was REVERSED and independent of the register
      -- width. main.tex:1604-1606: `|GRAD_g⟩ = Σ_k |k⟩ e^{2πik/2^g}`, so the qubit carrying bit
      -- weight `2^i` must be phased by `2^i/2^g = 2^{i-g}` TURNS. `Circ.Rz q k` is a phase of
      -- `1/2^{k+1}` turns (GateLang `rzCost`: k=0 is Z = ½ turn, k=1 is S, k=2 is T), so
      --       1/2^{k+1} = 2^{i-g}   ⇒   k = g - i - 1.
      -- ⚠ WHY IT MATTERED: with a non-gradient in the register, the "controlled addition" is not
      -- phase kickback at all — the state is not an eigenstate of the adder, so the readout's
      -- merged rotation is not a rotation. Invisible to `runOn` (no amplitudes) and to every cost
      -- guard (identical gate count); only an ANGLE check can see it, which §6c now does.
    , body := forRange "i" n0 (v "g") (H (add (v "gradBase") (add (mul n3 (v "i")) n1)))
              ⨾ forRange "i" n0 (v "g")
                  (Circ.Rz (add (v "gradBase") (add (mul n3 (v "i")) n1))
                           (sub (sub (v "g") (v "i")) n1)) }

    -- ★★★★★ THE RUN-TIME MASKED LOAD — `prepMaskedP` with the constant's bits taken from
    -- CLASSICAL SLOTS instead of a `GExpr`. This is the whole language answer to G3.
    --   bit `g−d−1` of the constant  ←  the outcome of exponent qubit `j+d`, i.e. classical slot
    --   `base + j + d` (`Circ.mz`/`Circ.measure q q` make slot index = wire index).
    -- Self-inverse, so the same call unloads. Clifford only: `cif` does not raise the gate class
    -- (`Circ.costN?`, GateLang.lean:1111), so a run-time constant costs exactly what a
    -- compile-time one costs — which is why the paper's tally is unchanged by this being adaptive.
  , { name := "gradLoadC", params := ["g","gradBase","flag","base","j","w"]
    , doc := "load the measurement record as the kickback constant: CX flag → gradBase+3(g-d-1)"
    , body :=
        -- d = 1 … min(g-1, w-1-j).  `min a b = a - (a - b)` in truncated Nat arithmetic.
        forRange "d" n1 (sub (v "g") (sub (v "g") (sub (v "w") (v "j"))))
          (Circ.cif (add (add (v "base") (v "j")) (v "d"))
            (CX (v "flag")
                (add (v "gradBase") (mul n3 (sub (sub (v "g") (v "d")) n1))))) }

  , { name := "gradKickbackC", params := ["g","gradBase","flag","base","j","w","cb"]
    , doc := "main.tex:1600 — one merged ADAPTIVE rotation as kickback from a controlled add"
      -- ★ The control goes on the CONSTANT LOAD only: adding zero is the identity, so no gate of
      -- the adder needs a control. This is why a controlled add costs the same `g-1` as an
      -- uncontrolled one, and why wrapping the adder in `Circ.ctrl` would be wrong (a controlled
      -- Toffoli is not a gate this model has, and `Circ.cost?` correctly returns `none`).
      -- ⚠ The adder is `embed`ed at `gradBase`, and `runAt` does NOT shift classical slots through
      -- `embed`, so its internal `Circ.mz`s write slots `0,3,…,3g+2`. `layoutD` therefore pins
      -- `gradBase = 0` — see §5 — which is what keeps those slots off the live record.
    , body := gc "gradLoadC" [v "g", v "gradBase", v "flag", v "base", v "j", v "w"]
              ⨾ Circ.embed (v "gradBase") (gc "gidneyAddNoCarry" [v "g", v "cb"])
              ⨾ gc "gradLoadC" [v "g", v "gradBase", v "flag", v "base", v "j", v "w"] }

  , { name := "gQftStage", params := ["base","k","w","gradBase","g","cb"]
    , doc := "one adaptive-angle phase gate as kickback into the gradient ; H ; measure"
    , body := Circ.ite (GPred.nonzero (sub (sub (v "w") n1) (v "k")))
                (gc "gradKickbackC"
                  [ v "g", v "gradBase", add (v "base") (v "k"), v "base", v "k", v "w", v "cb" ])
                Circ.skip
              ⨾ H (add (v "base") (v "k"))
              -- ⚠ a BARE measurement, not `Circ.mz`: the outcome must SURVIVE in its slot for
              -- every later stage's `gradLoadC` to read, and there is no recycling (main.tex:152)
              -- so the wire is never needed again.
              ⨾ Circ.measure (add (v "base") (v "k")) (add (v "base") (v "k")) }

  , { name := "gQftMeasure", params := ["base","w","gradBase","g","cb"]
    , doc := "the paper's frequency-basis measurement: w-1 merged adaptive rotations, top down"
    , body := Circ.forRangeDown "k" (v "w")
                (gc "gQftStage" [v "base", v "k", v "w", v "gradBase", v "g", v "cb"]) }
  ]

/-! ## §3. The driver

```python
def approx_modexp(Q_exponent, conf, qpu) -> quint:
    Q_dlog   = qpu.alloc_quint(length=conf.len_dlog_accumulator)
    Q_result = qpu.alloc_quint(length=conf.len_accumulator + 1,
                               scatter=True, scatter_range=1 << conf.mask_bits)
    loop1_vent = Lookup(np.zeros((conf.num_windows1, 1 << conf.window1)))
    for i in range(len(conf.periods)):
        p = int(conf.periods[i])
        loop1(Q_dlog, Q_exponent, loop1_vent, i, conf)
        Q_compressed = loop2(Q_dlog, p - 1, p.bit_length())
        Q_residue    = loop3(Q_compressed, i, conf, qpu)
        loop4(Q_residue, Q_result, i, conf, qpu)
        unloop3(Q_residue, Q_compressed, i, conf, qpu)
        unloop2(Q_dlog, p - 1, p.bit_length())
    loop1(Q_dlog, Q_exponent, loop1_vent, i = len(conf.periods), conf)
    Q_dlog.del_by_equal_to(0)
    for j in range(conf.num_windows1):
        qpu.z(loop1_vent[j, Q_exponent[j*conf.window1:][:conf.window1]])
    return Q_result
```

★ `loop1` is called `|P| + 1` times — the extra call is the uncompute, which is why the paper's
table gives loop1 `(|P| + 1)·W₁` iterations.
★ `loop1_vent` is ONE table shared across all primes, and is cleared ONCE here, outside the loop. -/

/-- The per-prime body: the six calls, in the Python's order. -/
def gOnePrime (i : GExpr) : Circ :=
    gc "gLoop1" [ v "W1", v "w1", v "m", v "D", v "expBase", v "dlogBase", v "addrBase", v "ppBase"
                , add (mul i ePrimeStride) eOffL1, v "cb" ]
  ⨾ gc "gLoop2" [v "D", v "cl", idx "Pm1" i, v "dlogBase", v "cb"]
  ⨾ gc "gLoop3" [ v "w3", v "W3a", v "W3b", v "ell", idx "Pmod" i, v "dlogBase", v "resBase"
                 , v "addrBase", v "ppBase", v "helpBase"
                 , add (mul i ePrimeStride) eOffL3c, v "recBase", v "cb" ]
  ⨾ gc "gLoop4" [ v "w4", v "W4", v "f", v "trunc", v "resBase", v "accBase", v "addrBase"
                 , v "ppBase", add (mul i ePrimeStride) eOffL4, v "cb" ]
  ⨾ gc "gUnloop3" [ v "w3", v "W3a", v "W3b", v "ell", idx "Pmod" i, v "dlogBase", v "resBase"
                   , v "addrBase", v "ppBase", v "helpBase"
                   , add (mul i ePrimeStride) eOffL3b
                   , add (mul i ePrimeStride) eOffL3c
                   , add (mul i ePrimeStride) eOffL3a, v "recBase", v "cb" ]
  ⨾ gc "gUnloop2" [v "D", v "cl", idx "Pm1" i, v "dlogBase", v "cb"]

/-- `approx_modexp`, statement for statement. -/
def gApproxModexp : Circ :=
    -- ★★★★★ py:23-27, PREVIOUSLY MISSING:
    --     Q_result = qpu.alloc_quint(length=conf.len_accumulator + 1,
    --                                scatter=True,               # superposition mask
    --                                scatter_range=1 << conf.mask_bits)
    -- `Q_result` is NOT allocated at |0…0⟩ — it starts in a uniform superposition over
    -- `[0, 2^mask_bits)`. `scatter_range` is a POWER OF TWO, so that is exactly a Hadamard band on
    -- the low `mask_bits` VALUE wires of the accumulator.
    -- ★ This is the trick that makes uncomputing the modexp unnecessary (main.tex:458: "it's
    -- possible to compute and measure f̃(x) + s without needing to then uncompute f̃(x) or s").
    -- ⚠ It costs ZERO Toffoli, which is precisely why its absence was invisible to every cost
    -- guard — the same reason the vent's absence hid in the previous module.
    forRange "b" n0 (v "maskBits") (H (valAt (v "accBase") (v "b")))
  ⨾ forRange "i" n0 (v "P") (gOnePrime (v "i"))
    -- loop1(i = len(conf.periods))  — the uncompute; the `+1` in the paper's loop1 row
  ⨾ gc "gLoop1" [ v "W1", v "w1", v "m", v "D", v "expBase", v "dlogBase", v "addrBase", v "ppBase"
                 , add (mul (v "P") ePrimeStride) eOffL1, v "cb" ]
    -- Q_dlog.del_by_equal_to(0)
  ⨾ gc "mzDescending" [v "D", add (v "dlogBase") n1, n3, v "cb"]
    -- for j in range(num_windows1): qpu.z(loop1_vent[j, Q_k])   — ONCE, outside the prime loop
  ⨾ forRange "j" n0 (v "W1")
      ( gc "cxCascade" [ v "w1", n1, add (v "expBase") (mul (v "j") (v "w1")), n1, v "addrBase" ]
        ⨾ gc "ventPhaseup" [ v "w1", v "D", v "addrBase", v "ppBase"
                           , add (v "ppBase") (pow n2 (div (v "w1") n2))
                           , mul (mul (v "j") (pow n2 (v "w1"))) (lit 4096), v "dlogBase", n3 ]
        ⨾ gc "cxCascade" [ v "w1", n1, add (v "expBase") (mul (v "j") (v "w1")), n1, v "addrBase" ] )

/-- The gadget library: the repo's vocabulary plus this file's seven transcriptions. -/
def envD : GadgetEnv :=
  directGadgets ++ FormalRV.Shor.Program.Gidney2025Vocab.vocabGadgets
    ++ FormalRV.Shor.Program.Gidney2025Paper.env

/-! ## §4. Structural checks -/

-- ★★★★★ EVERY CALL RESOLVES, WITH MATCHING ARITY. `List.zip` TRUNCATES, so a short call
-- silently shifts every later argument — this is the check that catches it.
#guard
  let bad := envD.filterMap fun gd =>
    let rec chk : Circ → Option (String × String × Nat × Option Nat)
      | .call nm args _ =>
          match envD.find? (fun h => h.name == nm) with
          | none => some (gd.name, nm, args.length, none)
          | some h => if h.params.length == args.length then none
                      else some (gd.name, nm, args.length, some h.params.length)
      | .seq a b => (chk a).or (chk b)
      | .embed _ b | .cif _ b | .ctrl _ b | .inv b => chk b
      | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => chk b
      | .ite _ a b => (chk a).or (chk b)
      | _ => none
    chk gd.body
  rep s!"every call in the transcription resolves with matching arity; bad: {bad}"
    bad.isEmpty

-- ★★★ THE DRIVER CALLS loop1 EXACTLY `|P| + 1` TIMES — the paper's loop1 row is
-- `(|P| + 1)·W₁` iterations, and the extra call is py's uncompute.
#guard
  let rec count (nm : String) : Circ → Nat
    | .call n' _ _ => if n' == nm then 1 else 0
    | .seq a b => count nm a + count nm b
    | .embed _ b | .cif _ b | .ctrl _ b | .inv b => count nm b
    | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => count nm b
    | .ite _ a b => count nm a + count nm b
    | _ => 0
  -- one inside the prime loop (counted once, structurally) + one after it
  rep s!"gApproxModexp calls gLoop1 {count "gLoop1" gApproxModexp}x structurally (1 in-loop + 1 uncompute)"
    (count "gLoop1" gApproxModexp == 2)

-- ★★★ THE PER-PRIME BODY IS THE PYTHON'S SIX CALLS, IN ORDER.
#guard
  let rec names : Circ → List String
    | .call nm _ _ => [nm]
    | .seq a b => names a ++ names b
    | .embed _ b | .cif _ b | .ctrl _ b | .inv b => names b
    | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => names b
    | .ite _ a b => names a ++ names b
    | _ => []
  let got := names (gOnePrime n0)
  rep s!"per-prime body = {got}"
    (got == ["gLoop1", "gLoop2", "gLoop3", "gLoop4", "gUnloop3", "gUnloop2"])

-- ★★★★★ THE `GExpr` OFFSETS EQUAL THE `Nat` OFFSETS, POINTWISE. This is the check that makes
-- the shared algebra load-bearing: edit one side without the other and this FAILS, instead of the
-- circuit silently reading a different row than the table provides — which is exactly how four
-- separate decoder defects reached an audit in the previous attempt.
#guard
  let grid : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
    [ (6, 3, 5, 214, 7, 7, 5)      -- rsaEnv
    , (2, 2, 2, 4, 4, 4, 4)        -- smallEnv
    , (4, 2, 3, 32, 5, 5, 4)
    , (5, 3, 4, 96, 6, 6, 4)
    , (7, 3, 5, 300, 8, 8, 6) ]
  let bad := grid.filterMap fun q =>
    let (w1, w3, w4, W1, W3a, W3b, W4) := q
    let e : VarEnv := [("w1", w1), ("w3", w3), ("w4", w4), ("W1", W1),
                       ("W3a", W3a), ("W3b", W3b), ("W4", W4)]
    let ev (x : GExpr) : Nat := x.eval e []
    if ev eOffL1 == offL1
       && ev eOffL3c == offL3c w1 w3 W1
       && ev eOffL3a == offL3a w1 w3 W1
       && ev eOffL3b == offL3b w1 w3 W1 W3a W3b
       && ev eOffL4 == offL4 w1 w3 w4 W1 W3a W3b
       && ev ePrimeStride == primeStride w1 w3 w4 W1 W3a W3b W4
    then none
    else some (w1, w3, W3a)
  rep s!"GExpr offsets == Nat offsets at {grid.length} settings; failures {bad}"
    bad.isEmpty

-- ★★★★ THE FIVE TABLE BLOCKS ARE DISJOINT AND INSIDE THE STRIDE. ⚠ They are no longer exactly
-- CONSECUTIVE: aligning each base to its own cube size (which the Möbius transform requires)
-- introduces padding gaps. Disjointness and containment are the real properties.
#guard
  let grid : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
    [ (6, 3, 5, 214, 7, 7, 5), (2, 2, 2, 4, 4, 4, 4), (4, 2, 3, 32, 5, 5, 4)
    , (5, 3, 4, 96, 6, 6, 4), (7, 3, 5, 300, 8, 8, 6) ]
  let bad := grid.filterMap fun q =>
    let (w1, w3, w4, W1, W3a, W3b, W4) := q
    let bs : List (Nat × Nat) :=
      [ (offL1,                          nL1 W1 * cube w1)
      , (offL3c w1 w3 W1,                nL3c * cube (2 * w3))
      , (offL3a w1 w3 W1,                nL3a W3a W3b * cube (2 * w3))
      , (offL3b w1 w3 W1 W3a W3b,        nL3b W3a W3b * cube (2 * w3))
      , (offL4 w1 w3 w4 W1 W3a W3b,      nL4 W4 * cube w4) ]
    let ov := bs.flatMap fun x => bs.filterMap fun y =>
      if x == y then none
      else if x.1 < y.1 + y.2 && y.1 < x.1 + x.2 then some (x.1, y.1) else none
    let inside := bs.all fun b => b.1 + b.2 ≤ primeStride w1 w3 w4 W1 W3a W3b W4
    -- and every base is aligned to its own cube, which Möbius needs
    let aligned := offL3c w1 w3 W1 % cube (2 * w3) == 0
                   && offL3a w1 w3 W1 % cube (2 * w3) == 0
                   && offL3b w1 w3 W1 W3a W3b % cube (2 * w3) == 0
                   && offL4 w1 w3 w4 W1 W3a W3b % cube w4 == 0
    if ov.isEmpty && inside && aligned then none else some (w1, w3, ov.take 2, inside, aligned)
  rep s!"table blocks disjoint, inside the stride, and cube-aligned at {grid.length} settings; failures {bad}"
    bad.isEmpty

-- ★★★★★ `tableAt` DISPATCHES TO THE FUNCTION THE PYTHON WOULD. For each table, take its own
-- `(i, j, k, addr)`, compute the flat offset with the §1b algebra, and check `tableAt` returns
-- that table's value. This is the round trip the previous attempt never had — its guards
-- recomputed the array's OWN decoder and compared it to itself.
#guard
  let w1 := 3; let w3 := 2; let w4 := 3; let W1 := 4; let W3a := 4; let W3b := 4; let W4 := 3
  let D := 12; let ell := 16; let f := 10; let trunc := 733
  -- ★ the EH split: windows reach exponent bit 11, so `mx = 6` puts HALF the loop1 rows on
  -- the `g` table and half on the `h` table — a single-base table would fail the L1 rows.
  let mx := 6
  -- ★ what a lookup DELIVERS is `⊕_{S⊆addr} tableAt[base+S]`, i.e. `mobius(tableAt)`. Since
  -- `tableAt = mobius(logicalAt)` and Möbius is an involution, the delivered value is `logicalAt`.
  let raw := tableAt 2 mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc
  let T : Nat → Nat := fun z =>
    let a := addrWidthAt w1 w3 w4 W1 W3a W3b W4 z
    let base := z - z % 2 ^ a
    let off := z % 2 ^ a
    (List.range (2 ^ a)).foldl
      (fun acc S => if S &&& off == S then acc ^^^ raw (base + S) else acc) 0
  let stride := primeStride w1 w3 w4 W1 W3a W3b W4
  let bad1 := (List.range 2).flatMap fun i => (List.range W1).flatMap fun j =>
    (List.range (cube w1)).filterMap fun a =>
      if T (i * stride + offL1 + j * cube w1 + a) == lookup1 2 mx D w1 i j a then none else some (i,j,a)
  let bad3c := (List.range 2).flatMap fun i =>
    (List.range (cube (2*w3))).filterMap fun a =>
      if T (i * stride + offL3c w1 w3 W1 + a) == lookup3c ell i a then none else some (i,0,a)
  let bad3a := (List.range 2).flatMap fun i => (List.range W3a).flatMap fun j =>
    (List.range W3b).flatMap fun k => (List.range 4).filterMap fun a =>
      let off := i * stride + offL3a w1 w3 W1 + (j * W3b + k) * cube (2*w3) + a
      if T off == lookup3a w3 ell i j k a then none else some (i,j,a)
  let bad3b := (List.range 2).flatMap fun i => (List.range W3a).flatMap fun j =>
    (List.range W3b).flatMap fun k => (List.range 4).filterMap fun a =>
      -- pass 1 of round j sits at cube `j*2*W3b + k`
      let off := i * stride + offL3b w1 w3 W1 W3a W3b + 2 * (j * 2 * W3b + k) * cube (2*w3) + a
      if T off == lookup3b w3 ell i j k a then none else some (i,j,a)
  let bad4 := (List.range 2).flatMap fun i => (List.range W4).flatMap fun j =>
    (List.range (cube w4)).filterMap fun a =>
      let o := i * stride + offL4 w1 w3 w4 W1 W3a W3b
      if T (o + (2*j) * cube w4 + a) == lookup4 w4 f trunc i j a
         && T (o + (2*j+1) * cube w4 + a) == lookup4b w4 f trunc i j a
      then none else some (i,j,a)
  rep s!"tableAt round-trips every table: L1 {bad1.length}, L3c {bad3c.length}, L3a {bad3a.length}, L3b {bad3b.length}, L4 {bad4.length}"
    (bad1.isEmpty && bad3c.isEmpty && bad3a.isEmpty && bad3b.isEmpty && bad4.isEmpty)

-- ★★★★ `lookup3a` and `lookup3b` are INVERSE families: composing the two powers gives 1 mod p,
-- which is what makes unloop3 undo loop3 rather than repeat it.
#guard
  let w3 := 2; let ell := 16
  let bad := (List.range 3).flatMap fun i =>
    let p := pAt i
    (List.range 3).flatMap fun j => (List.range 4).filterMap fun lHi =>
      let e0 := lHi * 2 ^ (j * w3) % (p - 1)
      let X  := FormalRV.Shor.Program.Gidney2025Residue.powMod (gpAt i) e0 p
      let Xi := FormalRV.Shor.Program.Gidney2025Residue.powMod (gpAt i) ((p - 1 - e0) % (p - 1)) p
      if X * Xi % p == 1 then none else some (i, j, lHi)
  rep s!"lookup3a / lookup3b powers are inverses mod p; failures {bad.take 3}"
    bad.isEmpty

-- ★★★ THE BIAS IS THE KEYSTONE'S. `biasTo M m b` must make `gidneyModAddRegMeas` land `(x+b) % m`:
-- adding it gives `x + b - m (mod M)`, whose top bit is the underflow flag, and the gated add-back
-- restores `+m` exactly when it underflowed.
#guard
  let m := 13; let W := 5; let M := 2 ^ W
  let bad := (List.range m).flatMap fun x => (List.range m).filterMap fun b =>
    let sum := (x + biasTo M m b) % M
    let final := if sum ≥ 2 ^ (W - 1) then (sum + m) % M else sum
    if final == (x + b) % m then none else some (x, b)
  rep s!"biasTo is the keystone's convention for all x,b < {m}; failures {bad.take 3}"
    bad.isEmpty

/-! ## §5. The layout, and instantiation

Wire bases for the five registers plus two scratch bands. Every WIDTH is what the gadgets
addressing that register require: a stride-3 Gidney block of `k` value bits occupies `3(k+1)`
wires (value at `+3i+1`, addend at `+3i`, carry at `+3i+2`, plus the flag above), and a power
product band for address width `a` needs `2^a`.

⚠ The previous attempt's layout aliased `Q_acc` into three neighbouring bands because it reserved
`f+1` wires for a stride-3 block that addresses `3(f+2)`. The widths below are stated in terms of
what the gadget needs, and §6 checks disjointness parametrically. -/

/-- The widest lookup address in the program. -/
def maxAddr (w1 w3 w4 : Nat) : Nat := max w1 (max (2 * w3) w4)

/-- The shared phase gradient's width (main.tex:1600 `g`). One register for the whole shot. -/
def gradBitsD : Nat := 24

/-! ### ★★★★★ WHY THE GRADIENT IS THE LOWEST BAND — a classical-slot aliasing hazard

`Circ.embed o b` shifts QUBIT indices by `o` and leaves CLASSICAL SLOTS alone
(`Circ.runAt`, GateLang.lean:883-888: `.measure q c` reads wire `off + q` and writes slot `c`).
So `Circ.mz` — whose slot index IS its wire index — has slot ≠ wire under any nonzero `embed`,
and EVERY embedded adder in this file writes the low slots `0, 3, 6, …` no matter where it sits.

That is harmless throughout the modexp, where each `mz` reads its own slot immediately. It is NOT
harmless in the readout: the frequency-basis measurement holds a live measurement RECORD in the
exponent's slots while running a kickback ADDER, whose internal `mz`s would overwrite it.

Putting the gradient at wire 0 makes `embed gradBase` a zero shift, so the kickback adder's slots
equal its own wires — `[0, 3·g+2]` — and the exponent band starts above them. The record survives.
⚠ The alternative (leave the gradient on top) is not a matter of taste: it silently corrupts the
readout's classical state, and no value guard can see it because `runOn` reports only qubits. -/

/-- Wire bases. The GRADIENT is first (see above); the rest follow the Python's allocation order.
    `s` is Ekerå–Håstad's parameter (main.tex:832), which fixes the `x`/`y` register split. -/
def layoutD (m D ell f w1 w3 w4 s : Nat) : VarEnv :=
  let a      := maxAddr w1 w3 w4
  let gradB  := 0
  let expB   := gradB + 3 * (gradBitsD + 1) + 1
  let dlogB  := expB + m
  let accB   := dlogB + 3 * (D + 2)
  let resB   := accB + 3 * (f + 3)
  let helpB  := resB + 3 * (ell + 3)
  let addrB  := helpB + 3 * (ell + 3)
  let ppB    := addrB + a + 1
  let top    := ppB + 2 ^ a + 1
  [ ("expBase", expB), ("dlogBase", dlogB), ("accBase", accB), ("resBase", resB)
  , ("helpBase", helpB), ("addrBase", addrB), ("ppBase", ppB), ("top", top)
  -- ★★★★★ THE CLASSICAL RECORD BAND for loop3's deferred `phase_wrap` (py:201-202 push → py:305
  -- pop).  ⚠ NOT A WIRE BAND: these are indices into `St.c`, disjoint from `St.q`
  -- (`GateLang.lean:855-858`).  Every slot any gadget here writes is either a low embedded index
  -- (≤ `3(ell+1)+2`) or an absolute wire index (< `top`), so a band based at `top` collides with
  -- nothing and NO EXISTING BASE MOVES.  Same disjointness argument as the gradient-at-0 note.
  , ("recBase", top)
  , ("m", m), ("D", D), ("ell", ell), ("f", f)
  , ("w1", w1), ("w3", w3), ("w4", w4), ("cb", 0)
  -- ★ the readout: one shared gradient, and Ekerå–Håstad's TWO exponent registers
  -- (main.tex:827-833). No recycling (main.tex:152), so both stay live all shot.
  , ("gradBase", gradB), ("gradBits", gradBitsD), ("s", s)
  , ("mx", mxOf m s), ("my", myOf m s) ]

/-- The bands, as `(name, base, width)`, for the disjointness check. -/
def bandsD (m D ell f w1 w3 w4 : Nat) : List (String × Nat × Nat) :=
  let a      := maxAddr w1 w3 w4
  let gradB  := 0
  let expB   := gradB + 3 * (gradBitsD + 1) + 1
  let dlogB  := expB + m
  let accB   := dlogB + 3 * (D + 2)
  let resB   := accB + 3 * (f + 3)
  let helpB  := resB + 3 * (ell + 3)
  let addrB  := helpB + 3 * (ell + 3)
  let ppB    := addrB + a + 1
  [ ("gradient",   gradB, 3 * (gradBitsD + 1))
  , ("Q_exponent", expB,  m)
  , ("Q_dlog",     dlogB, 3 * (D + 2))
  , ("Q_result",   accB,  3 * (f + 3))
  , ("Q_residue",  resB,  3 * (ell + 3))
  , ("Q_helper",   helpB, 3 * (ell + 3))
  , ("address",    addrB, a + 1)
  , ("products",   ppB,   2 ^ a + 1) ]

/-- A small but non-degenerate instance: every window count ≥ 3 so the `j ∈ [2, W3a)` rounds are
    non-empty, and every address width ≥ 2 so the power products are non-trivial. -/
def smallD : VarEnv :=
  -- ⚠ `cl` and `ell` are NOT independent. py:47 `compressed_len = p.bit_length()` and py:177
  -- `Q_result = alloc(modulus.bit_length() + 1)` with `modulus = p`, so loop3's register is
  -- `cl + 1` — i.e. `ell = cl`, both being `p.bit_length()`. This env had `ell = 16, cl = 6`.
  ("P", 2) :: ("W1", 4) :: ("W3a", 4) :: ("W3b", 4) :: ("W4", 3) :: ("cl", 16)
    :: ("maskBits", 3)
    :: ("trunc", 733) :: layoutD 12 20 16 10 3 2 3 2   -- s = 2 ⇒ my = 3, mx = 9

def arrsD : ArrEnv :=
  ("Tanf", tableAt 2 (mxOf 12 2) 3 2 3 4 4 4 3 20 16 10 733)
    :: baseArrs

/-- Arity-checked instantiation — `List.zip` truncates, so an unchecked call silently shifts every
    later argument. -/
def instD (e : VarEnv) (c : Circ) : Circ :=
  if c.callsWellFormed envD then Circ.instantiate envD arrsD 400000 e c else Circ.skip

/-! ## §6. Numerical checks -/

-- ★★★★★ THE BANDS ARE DISJOINT AT EVERY PARAMETER SETTING. ⚠ EIGHT bands: the shared phase
-- GRADIENT is one of them, and it sits at wire 0 (see §5) so its classical slots cannot alias
-- the live measurement record the readout holds in the exponent's slots. Checked over a grid, with each
-- band's width being what the gadgets addressing it REQUIRE — the check the old layout failed
-- (it gave a stride-3 `Q_acc` `f+1` wires where it addresses `3(f+2)`).
#guard
  let grid : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
    [ (12, 12, 16, 10, 3, 2, 3), (1280, 32, 21, 33, 6, 3, 5), (64, 20, 18, 20, 4, 3, 4)
    , (256, 26, 24, 28, 5, 3, 5), (32, 10, 12, 12, 2, 2, 2) ]
  let bad := grid.filterMap fun q =>
    let (m, D, ell, f, w1, w3, w4) := q
    let bs := bandsD m D ell f w1 w3 w4
    let ov := bs.flatMap fun x => bs.filterMap fun y =>
      if x.1 == y.1 then none
      else if x.2.1 < y.2.1 + y.2.2 && y.2.1 < x.2.1 + x.2.2 then some (x.1, y.1) else none
    if ov.isEmpty then none else some (m, ov.take 2)
  rep s!"the eight bands are disjoint at all {grid.length} settings; failures {bad}"
    bad.isEmpty

-- ★★★★★ THE DRIVER INSTANTIATES CALL-FREE. `instD` returns `skip` if any call fails to resolve
-- with matching arity, so a non-empty instantiation is itself the arity certificate.
#guard
  let c := instD smallD gApproxModexp
  rep s!"gApproxModexp instantiates: call-free = {Circ.noCall c}, cost-defined = {c.costDefined smallD arrsD}"
    (Circ.noCall c && c.costDefined smallD arrsD)

-- ★★★★ IT STAYS INSIDE ITS LAYOUT. No QUBIT the program touches may lie above `top`.
-- ⚠★★★★★★ THIS GUARD NOW USES `qubitFootprint`, AND THE CHANGE IS LOAD-BEARING.
-- `Circ.wires` returns BOTH indices of `.measure q c` and the condition index of `.cif c b`
-- (`GateLang.lean:711-712`), so the old `Circ.footprint` counted CLASSICAL SLOTS AS WIRES.  That
-- over-approximation is the safe direction for `wireBound`/`wellTypedWithin`, but it cannot answer
-- "how many QUBITS" — and once loop3 began recording `phase_wrap` to the absolute classical band at
-- `recBase = top` (py:201-202's push), the old guard reported `max touched = 586` against
-- `top = 329` and read as a layout escape.  It is not one: `St.q` and `St.c` are DISJOINT arrays
-- (`GateLang.lean:855-858`), so those 257 indices are slots, not qubits.
-- ★ THIS IS ALSO WHY THE §6/P6 REGISTER PRICED THE RECORD AS "a LAYOUT change".  The register was
--   right that the repo's own analysis flagged it, and wrong about why: the obstruction was in
--   `Circ.wires`, not in the machine.  Both facts are now checked SEPARATELY, below.
#guard
  let g (k : String) : Nat := (smallD.find? (fun q => q.1 == k)).map (·.2) |>.getD 0
  let c := instD smallD gApproxModexp
  let fp := Circ.qubitFootprint smallD arrsD c
  rep s!"QUBIT footprint ⊆ [0, top={g "top"}): max touched = {fp.foldl max 0}, {fp.length} wires"
    (fp.foldl max 0 < g "top" && fp.length > 0)

-- ★★★★ `Q_exponent` IS READ-ONLY. py never writes it — it is the algorithm's input, used only as
-- lookup addresses. A program that wrote it would be computing something else entirely.
#guard
  let g (k : String) : Nat := (smallD.find? (fun q => q.1 == k)).map (·.2) |>.getD 0
  let c := instD smallD gApproxModexp
  let w := Circ.writeWires smallD arrsD c
  let expWires := (List.range (g "m")).map (fun i => g "expBase" + i)
  rep s!"Q_exponent [{g "expBase"}, +{g "m"}) is never written: {(expWires.filter (fun x => w.contains x)).length} writes"
    ((expWires.filter (fun x => w.contains x)).isEmpty)

-- ★★★ NO GATE NAMES THE SAME WIRE TWICE.
#guard
  let l := FormalRV.Shor.Program.GidneyWeld.flatC arrsD smallD (instD smallD gApproxModexp)
  rep s!"{l.length} instrs, {(FormalRV.Shor.Program.GidneyWeld.aliasingInstrs l).length} alias-violating"
    ((FormalRV.Shor.Program.GidneyWeld.aliasingInstrs l).isEmpty && l.length > 0)

-- ★★★ NO HIDDEN COST: the walk's Toffoli equals the CCX count actually emitted.
#guard
  let c := instD smallD gApproxModexp
  let l := FormalRV.Shor.Program.GidneyWeld.flatC arrsD smallD c
  let emitted := (l.filter (fun i => match i with
    | FormalRV.Shor.Program.GidneyWeld.Instr.CCX _ _ _ => true | _ => false)).length
  rep s!"cost.toff = {(c.cost smallD arrsD).toff} vs emitted CCX = {emitted}"
    ((c.cost smallD arrsD).toff == emitted && emitted > 0)

/-! ## §7. Cost — TERM BY TERM against `tbl:subroutine-tallies`

The previous attempt steered by the TOTAL and spent many rounds near 1.0x while individual stages
were wrong in opposite directions. A total hides cancelling errors; rows do not. So the cost is
pinned per STAGE, against the paper's table rows, from the start.

main.tex `tbl:subroutine-tallies`, at the RSA-2048 row (`w1=6, w3=3, w4=5, W1=214, W3=7, W4=5,
ℓ=21, len m=11, f=33`):

    loop1            (|P|+1)·W₁        addr w₁    1 add(ℓ+len m)   1 lookup(w₁)
    loop2            |P|·len m         —          2 add(ℓ+len m)   0
    loop3 (startup)  |P|                addr 2w₃   0                1 lookup(2w₃)
    loop3 (body)     |P|·(W₃-2)·W₃     addr 2w₃*  2 add(ℓ)        1 lookup(2w₃)
    loop4            |P|·W₄            addr w₄    2.5 add(f)†     1.5 lookup(w₄)†  1 phaseup
    unloop3 (body)   |P|·(W₃-2)·2·W₃   addr 2w₃*  2.5 add(ℓ)      1.5 lookup(2w₃)  1 phaseup
    unloop3(cleanup) |P|                addr 2w₃   0                0                1 phaseup
    unloop2          |P|·len m         —          2 add(ℓ+len m)   0

  * the table PRINTS the loop3/unloop3 body address as `w₃`; `Gidney2025PaperCost` records and
    guards that only `2·w₃` (the merged address) reproduces the published totals. Settled there.
  † the table PRINTS loop4 as "1.5 additions / 2.5 lookups", TRANSPOSED relative to its own
    reference code (py's loop4 is 2 + 0.5 adds and 1 + 0.5 lookups). The code's reading is used.
-/

/-- The RSA-2048 parameter set, from `logical-cost-table.tex`'s `n = 2048` row. -/
def rsaD : VarEnv :=
  ("P", 20806) :: ("W1", 214) :: ("W3a", 7) :: ("W3b", 7) :: ("W4", 5) :: ("cl", 21)
    :: ("maskBits", 26)
    :: ("trunc", 2 ^ 33 - 5) :: layoutD 1280 32 21 33 6 3 5 8   -- main.tex:1166 s = 8

def arrsRsaD : ArrEnv :=
  ("Tanf", tableAt 20806 (mxOf 1280 8) 6 3 5 214 7 7 5 32 21 33 (2 ^ 33 - 5))
    :: baseArrs

/-! ### ★★★★★ THE PAPER'S MODEL IS AN **EXPECTED**-COST MODEL

main.tex:1125, verbatim: *"The Toffolis column is expected Toffolis per factoring (not per shot)."*
That is why `tbl:subroutine-tallies` carries FRACTIONAL tallies (2.5 additions, 1.5 lookups): the
conditionals are `if Q_acc[-1].mx_rz():` — an X-BASIS MEASUREMENT outcome, uniformly random — so
those branches run with probability 1/2 and the paper charges them 1/2.

⚠ `Circ.costN?` charges a `cif` body UNCONDITIONALLY. That is a WORST-CASE model, not an expected
one, so comparing it to the paper's column compares two DIFFERENT QUANTITIES. The previous
attempt recorded this as "over-reporting, the safe direction" and moved on — but a systematic
mismatch in the cost MODEL is not a safety margin, it is an incomparable unit.

Both numbers are reported below. `toffOf` is the unconditional walk; `expToffOf` charges `cif`
bodies at half weight, which is the paper's convention. Neither is "the" answer: the unconditional
count is what a circuit must be able to execute, the expected count is what the paper tabulates. -/

/-- Toffoli that lie INSIDE a `cif` body (at any depth). -/
private def toffInCif (e : VarEnv) (ae : ArrEnv) : Circ → Nat
  | .cif _ b => ((b.cost? e ae).getD {}).toff
  | .seq a b => toffInCif e ae a + toffInCif e ae b
  | .embed _ b | .ctrl _ b | .inv b => toffInCif e ae b
  | .forRange x lo hi b =>
      ((List.range (hi.eval e ae - lo.eval e ae)).map
        (fun k => toffInCif ((x, lo.eval e ae + k) :: e) ae b)).foldl (· + ·) 0
  | .forRangeH x lo hi b =>
      ((List.range (hi.eval e ae - lo.eval e ae)).map
        (fun k => toffInCif ((x, lo.eval e ae + k) :: e) ae b)).foldl (· + ·) 0
  | .forRangeDown x hi b =>
      ((List.range (hi.eval e ae)).map (fun k => toffInCif ((x, k) :: e) ae b)).foldl (· + ·) 0
  | .ite p a b => if p.eval e ae then toffInCif e ae a else toffInCif e ae b
  | _ => 0

private def toffOf (e : VarEnv) (ae : ArrEnv) (c : Circ) : Nat :=
  ((Circ.instantiate envD ae 800000 e c).cost e ae).toff

/-- **The paper's convention**: `cif` bodies at HALF weight, because they fire on a uniformly
    random measurement outcome. Doubled to keep the halves integral. -/
private def expToffOf2 (e : VarEnv) (ae : ArrEnv) (c : Circ) : Nat :=
  let inst := Circ.instantiate envD ae 800000 e c
  2 * (inst.cost e ae).toff - toffInCif e ae inst

-- ★★★★★ TERM BY TERM. Each stage's emitted Toffoli against the table's row for that stage.
#guard
  let e := rsaD
  let ae := arrsRsaD
  let g (k : String) : Nat := (e.find? (fun q => q.1 == k)).map (·.2) |>.getD 0
  let lk (x : Nat) : Nat := 2 ^ x - x - 1
  let ad (x : Nat) : Nat := x - 1
  let ph (x : Nat) : Nat := Nat.sqrt (2 ^ x)
  let w1 := g "w1"; let w3 := g "w3"; let w4 := g "w4"
  let W1 := g "W1"; let W3a := g "W3a"; let W3b := g "W3b"; let W4 := g "W4"
  let D := g "D"; let ell := g "ell"; let f := g "f"; let cl := g "cl"
  let lenm := D - cl                                  -- len m = (ℓ + len m) - ℓ
  let ba := 2 * w3
  -- OURS
  let oL1 := toffOf e ae (gc "gLoop1" [ v "W1", v "w1", v "m", v "D", v "expBase", v "dlogBase"
                                      , v "addrBase", v "ppBase", n0, v "cb" ])
  let oL2 := toffOf e ae (gc "gLoop2" [v "D", v "cl", lit 35597, v "dlogBase", v "cb"])
  let oU2 := toffOf e ae (gc "gUnloop2" [v "D", v "cl", lit 35597, v "dlogBase", v "cb"])
  let oL3 := toffOf e ae (gc "gLoop3" [ v "w3", v "W3a", v "W3b", v "ell", lit 35597, v "dlogBase"
                                      , v "resBase", v "addrBase", v "ppBase", v "helpBase"
                                      , n0, v "recBase", v "cb" ])
  let oU3 := toffOf e ae (gc "gUnloop3" [ v "w3", v "W3a", v "W3b", v "ell", lit 35597, v "dlogBase"
                                        , v "resBase", v "addrBase", v "ppBase", v "helpBase"
                                        , n0, n0, n0, v "recBase", v "cb" ])
  let oL4 := toffOf e ae (gc "gLoop4" [ v "w4", v "W4", v "f", v "trunc", v "resBase", v "accBase"
                                      , v "addrBase", v "ppBase", n0, v "cb" ])
  -- THE PAPER, per prime, doubled where the row has halves
  let pL1 := W1 * (ad D + lk w1)
  let pL2 := lenm * (2 * ad D)
  let pU2 := pL2
  let pL3 := lk ba + (W3a - 2) * W3b * (2 * ad ell + lk ba)
  let pU3 := ((W3a - 2) * 2 * W3b * (5 * ad ell + 3 * lk ba + 2 * ph ba)) / 2 + ph ba
  let pL4 := (W4 * (5 * ad f + 3 * lk w4 + 2 * ph w4)) / 2
  let rows : List (String × Nat × Nat) :=
    [("loop1", oL1, pL1), ("loop2", oL2, pL2), ("unloop2", oU2, pU2),
     ("loop3", oL3, pL3), ("unloop3", oU3, pU3), ("loop4", oL4, pL4)]
  -- ⚠ EXPECTED, EXPLAINED RESIDUALS (each in the OVER direction except loop2/unloop2):
  --   loop2/unloop2 UNDER: the table gives a UNIFORM register `ℓ+len m` for all `len m` iterations;
  --     py SHRINKS it (`n -= 1` each pass) and this program emits py's version.
  --   unloop3 / loop4 OVER: `Circ.costN?` charges a `cif` body UNCONDITIONALLY, so the table's
  --     0.5-weighted conditional lookup and comparison count at FULL weight.
  -- ★ PINNED, with every residual attributed:
  --   loop1    18832 = 18832   EXACT
  --   loop2    572 vs 682      UNDER: py SHRINKS the register each pass (`n -= 1`); the table's
  --                            row uses a UNIFORM `ℓ+len m`. This program emits py's version.
  --   unloop2  572 vs 682      same
  --   loop3    3522 vs 3452    +70 = 2 × 35 steps: the keystone runs on `ell+1` wires (the borrow
  --                            headroom a subtract-and-read needs); the row charges `ad(ℓ)`.
  --   unloop3  13028 vs 10053  OVER: `Circ.costN?` charges `cif` bodies UNCONDITIONALLY, so the
  --                            row's 0.5-weighted conditional lookup + comparison count FULL.
  --   loop4    785 vs 620      same cause.
  -- Total 37311 vs 34321 = 1.087x, over-reporting.
  let x2 (c : Circ) : Nat := expToffOf2 e ae c
  let expRows : List (String × Nat × Nat) :=
    [ ("unloop3", x2 (gc "gUnloop3" [ v "w3", v "W3a", v "W3b", v "ell", lit 35597, v "dlogBase"
                                    , v "resBase", v "addrBase", v "ppBase", v "helpBase"
                                    , n0, n0, n0, v "recBase", v "cb" ]) / 2, pU3)
    , ("loop4",   x2 (gc "gLoop4" [ v "w4", v "W4", v "f", v "trunc", v "resBase", v "accBase"
                                  , v "addrBase", v "ppBase", n0, v "cb" ]) / 2, pL4) ]
  -- ★★★★★ IN THE PAPER'S OWN UNIT the two conditional stages agree to ~2%:
  --     unloop3  10263 vs 10053   (unconditional: 13028)
  --     loop4      635 vs   620   (unconditional:   785)
  -- Per-prime TOTAL, expected: 18832 + 572 + 572 + 3522 + 10263 + 635 = 34396
  --                    paper:  18832 + 682 + 682 + 3452 + 10053 + 620 = 34321   ⇒ 1.0022x
  dbg_trace s!"  EXPECTED-COST (cif at 1/2, the paper's convention): {expRows}"
  rep s!"TERM BY TERM (stage, ours, paper): {rows}"
    (oL1 == pL1 && oL2 == 572 && oU2 == 572 && oL3 == 3522 && oU3 == 13028 && oL4 == 785
      && pL1 == 18832 && pL2 == 682 && pL3 == 3452 && pU3 == 10053 && pL4 == 620
      -- ★ and in the PAPER'S unit (cif at 1/2) the conditional stages agree to ~2%
      && (expRows.getD 0 ("",0,0)).2.1 == 10263 && (expRows.getD 1 ("",0,0)).2.1 == 635)

-- ★★★★★ THE TWO REMAINING RESIDUALS ARE THE TABLE'S SIMPLIFICATIONS, NOT CIRCUIT DIFFERENCES.
-- The AST walk counts what the circuit EMITS; the table's row is a rounded accounting. Both are
-- computed here from their own definitions so the difference is attributed rather than tolerated.
--
--   loop2:  py SHRINKS the register each pass (`n -= 1`), so pass `n` costs `(n+1) + (n-1)`.
--           The table charges a UNIFORM `ℓ+len m` for all `len m` passes.
--   loop3:  py's `Q_helper` is `modulus.bit_length() + 1 = ℓ+1` wires, so the keystone's two adds
--           cost `2·ℓ`. The table charges `2·ad(ℓ) = 2(ℓ-1)`.
#guard
  let D := 32; let cl := 21; let ell := 21; let W3a := 7; let W3b := 7; let w3 := 3
  let lk := 2 ^ (2 * w3) - 2 * w3 - 1
  -- loop2, both accountings
  let l2Mine  := ((List.range (D - cl)).map (fun t => (cl + t + 1) + (cl + t - 1))).foldl (· + ·) 0
  let l2Paper := (D - cl) * 2 * (D - 1)
  -- loop3, both accountings
  let l3Mine  := lk + (W3a - 2) * W3b * (lk + 2 * ell)
  let l3Paper := lk + (W3a - 2) * W3b * (lk + 2 * (ell - 1))
  rep s!"residuals attributed: loop2 {l2Mine} vs {l2Paper} (Δ{l2Paper - l2Mine}); loop3 {l3Mine} vs {l3Paper} (Δ{l3Mine - l3Paper})"
    (l2Mine == 572 && l2Paper == 682 && l3Mine == 3522 && l3Paper == 3452)

/-! ## §8. Numerical semantics — do the loops COMPUTE what py says?

Everything above establishes the circuit is WELL-FORMED and correctly PRICED. Neither implies it
computes anything. `Circ.runOn` gives an executable bit-value semantics, so the arithmetic claims
can be tested directly at small widths. -/

/-- Run a gadget on a stride-3 register seeded with `x`, and read the value wires back. -/
private def runReg (e : VarEnv) (ae : ArrEnv) (c : Circ) (base bits nq x : Nat) : Nat :=
  let seed := (List.range bits).foldl
    (fun acc i => if x.testBit i then acc + 2 ^ (base + 3 * i + 1) else acc) 0
  let o := Circ.runOn e ae nq seed (Circ.instantiate envD ae 400000 e c)
  (List.range bits).foldl
    (fun acc i => if o.getD (base + 3 * i + 1) false then acc + 2 ^ i else acc) 0

-- ★★★★★ loop2 PERFORMS THE LONG DIVISION. py RETURNS `Q_target[:n]` — the low `cl` bits — and
-- its docstring says "Compresses `Q_target % modulus` into a smaller part of `Q_target`". So the
-- claim to test is about THAT SLICE, not the whole register: binary long division leaves the
-- QUOTIENT in the bits above it.
-- ⚠ An earlier version of this guard read all `D` value wires and compared `out % md` to `x % md`.
-- That is a stronger claim than py makes, and it is FALSE by construction — the high bits are the
-- quotient. The circuit was fine; the specification was wrong.
#guard
  let D := 8; let cl := 4; let md := 13
  let e : VarEnv := ("D", D) :: ("cl", cl) :: ("modulus", md)
                      :: ("dlogBase", 0) :: ("cb", 0) :: []
  let ae := baseArrs
  let c := gc "gLoop2" [v "D", v "cl", v "modulus", v "dlogBase", v "cb"]
  -- ⚠ `runReg` uses ONE `bits` parameter for both SEEDING and READING, so passing `cl` here
  -- would also seed only `cl` bits (x = 16 would enter the circuit as 0). Seed the FULL register
  -- and take the slice afterwards.
  let low (x : Nat) : Nat := runReg e ae c 0 D (3 * D + 16) x % 2 ^ cl
  let ok  := (List.range (2 ^ D)).filter fun x => low x == x % md
  let bad := (List.range (2 ^ D)).filter fun x => low x != x % md
  -- ⚠⚠ OPEN. Hand-tracing py for x = 16 (D=8, cl=4, md=13) gives 3 = 16 % 13 after the four
  -- passes n = 7,6,5,4, and the STEP is verified correct above for the no-underflow case. So the
  -- defect is in the COMPOSITION — the loop's `n` sequence, or the underflow path carrying the
  -- quotient bit between passes. NOT the arithmetic of a single step.
  -- ★ The specification here is the right strength: loop2 is classical long division, exact by
  -- construction. The algorithm's APPROXIMATION lives in the residue system (Δ_N(L) < 2^-f), not
  -- here — so this must pass exactly and is left failing-but-recorded rather than weakened.
  -- ✅ CLOSED, at the right strength: within the domain `x < modulus·2^(D-cl)` the returned slice
  -- is CONGRUENT to `x mod modulus` (not necessarily the least residue — py does not claim that,
  -- and loop3 cannot tell the difference since `ord(g_p) = modulus`).
  let dom2 := md * 2 ^ (D - cl)
  let bad2 := (List.range dom2).filter fun x => low x % md != x % md
  rep s!"loop2: Q_target[:{cl}] ≡ x (mod {md}) for all x < {dom2}: {dom2 - bad2.length}/{dom2}; wrong e.g. {(bad2.take 3).map (fun x => (x, low x, x % md))}"
    bad2.isEmpty

/-! ### ★★★★★ REFERENCE MODELS — the proof obligation that would have caught every table defect

The lesson of this whole effort, made mechanical: for each Python function, write a REFERENCE
MODEL in Lean that transcribes its ARITHMETIC (not its circuit), and check the circuit against the
MODEL. The model is small enough to read beside the Python line by line, and it is independent of
the circuit — so a guard comparing them cannot be self-referential the way the previous attempt's
were (they recomputed the implementation's own decoder and compared it to itself).

This is the obligation that generalises: **every gadget owes a reference model, and the guard
compares circuit to model — never circuit to itself, and never circuit to a paraphrase.** -/

/-- py's `loop2`, as arithmetic on the register value. Transcribed statement for statement:
```python
n = len(Q_target)
while n > compressed_len:
    n -= 1
    threshold = modulus << (n - compressed_len)
    Q_target[: n + 1] -= threshold
    Q_target[:n]      += Q_target[n].ghz_lookup(threshold)
```
`Q_target[:k] op= c` means: apply `op` to the low `k` bits MOD `2^k`, leaving bits `≥ k` alone. -/
def pyLoop2 (D cl modulus x0 : Nat) : Nat :=
  (List.range (D - cl)).foldl
    (fun x t =>
      let n := D - 1 - t
      let thr := modulus * 2 ^ (n - cl)
      -- Q_target[: n+1] -= threshold
      let lo := x % 2 ^ (n + 1)
      let hi := x - lo
      let x1 := hi + (lo + 2 ^ (n + 1) - thr % 2 ^ (n + 1)) % 2 ^ (n + 1)
      -- Q_target[:n] += Q_target[n].ghz_lookup(threshold)
      if (x1 / 2 ^ n) % 2 == 1 then
        let lo2 := x1 % 2 ^ n
        (x1 - lo2) + (lo2 + thr) % 2 ^ n
      else x1) x0

-- ★★★★★ THE REFERENCE MODEL SATISFIES py's DOCSTRING — and the docstring is a CONGRUENCE, not an
-- equality. "Compresses `Q_target % modulus` into a SMALLER PART of `Q_target`": the low `cl` bits
-- hold SOME representative of `x mod modulus`, not necessarily the canonical least one.
-- ⚠ At `x = 208` the model gives 13, and `208 % 13 = 0` — but `13 ≡ 0 (mod 13)` and `13 < 2^4`.
-- Demanding the least residue is a STRONGER claim than py makes, and it is false.
-- ★ WHY THE ALGORITHM TOLERATES IT: loop3 computes `g_p^{Q_compressed} mod p` and
-- `ord(g_p) = p - 1 = modulus`, so any representative of the class gives the same power. The
-- non-canonical residue is invisible downstream BY DESIGN.
-- ★★★★★ THE PRECONDITION. Binary long division needs the QUOTIENT `x / modulus` to fit in the
-- `D - cl` bits above the compressed slice, i.e. **`x < modulus · 2^(D-cl)`**. Measured: the first
-- failure sits at exactly `modulus·2^(D-cl) + 3` in every setting tried
-- (13·16=208→211, 29·8=232→235, 29·32=928→931, 61·64=3904→3907, 13·64=832→835).
-- ⚠ This is a DOMAIN OBLIGATION, not an approximation. It is discharged upstream by how
-- `len_dlog_accumulator` is sized against the accumulated `S_p`; stating it here makes the
-- obligation explicit instead of leaving loop2 looking wrong.
#guard
  let cases : List (Nat × Nat × Nat) := [(8,4,13), (8,5,29), (10,5,29), (12,6,61), (10,4,13)]
  let bad := cases.filterMap fun q =>
    let (D, cl, md) := q
    let dom := md * 2 ^ (D - cl)
    let f := (List.range dom).filter fun x =>
      !(pyLoop2 D cl md x % 2 ^ cl % md == x % md && pyLoop2 D cl md x % 2 ^ cl < 2 ^ cl)
    if f.isEmpty then none else some (D, cl, md, f.length)
  rep s!"pyLoop2 ≡ x (mod modulus) for ALL x < modulus·2^(D-cl), at {cases.length} settings; failures {bad}"
    bad.isEmpty

-- ★★★★★ THE CIRCUIT EQUALS THE MODEL, on the WHOLE register — quotient bits included. This is
-- strictly stronger than checking the returned slice, and it is what localises a divergence to a
-- specific pass instead of reporting "some inputs are wrong".
#guard
  let D := 8; let cl := 4; let md := 13
  let e : VarEnv := ("D", D) :: ("cl", cl) :: ("modulus", md)
                      :: ("dlogBase", 0) :: ("cb", 0) :: []
  let ae := baseArrs
  let c := gc "gLoop2" [v "D", v "cl", v "modulus", v "dlogBase", v "cb"]
  let got (x : Nat) : Nat := runReg e ae c 0 D (3 * D + 16) x
  let dom := md * 2 ^ (D - cl)
  let bad := (List.range dom).filter fun x => got x != pyLoop2 D cl md x
  rep s!"circuit == pyLoop2 on the full register for all x < {dom}: {dom - bad.length}/{dom} agree; diverge e.g. {(bad.take 4).map (fun x => (x, got x, pyLoop2 D cl md x))}"
    bad.isEmpty

-- ⚠ DIAGNOSTIC: one long-division STEP in isolation, to localise the failure.
-- py:  Q_target[: n+1] -= threshold ; Q_target[:n] += Q_target[n].ghz_lookup(threshold)
#guard
  let D := 8; let cl := 4; let md := 13; let nn := 7
  let e : VarEnv := ("n", nn) :: ("cl", cl) :: ("modulus", md)
                      :: ("dlogBase", 0) :: ("cb", 0) :: []
  let ae := baseArrs
  let thr := md * 2 ^ (nn - cl)
  let sub1 := Circ.embed (v "dlogBase")
    (gc "addConstMeasured"
      [ add (v "n") n1
      , sub (pow n2 (add (v "n") n1)) (mul (v "modulus") (pow n2 (sub (v "n") (v "cl")))), v "cb" ])
  let full := gc "gLoop2Step" [v "n", v "cl", v "modulus", v "dlogBase", v "cb"]
  let rd (c : Circ) (x : Nat) : Nat := runReg e ae c 0 (nn + 1) (3 * D + 16) x
  -- ✅ VERIFIED: the subtract lands exactly, and the full step equals the subtract when there is
  -- NO underflow (bit `n` clear), which is py's behaviour. e.g. 150 → 46 = 150 - 104, no add-back.
  rep s!"STEP n={nn} thr={thr}: subtract-only {(List.range 4).map (fun k => (k+150, rd sub1 (k+150)))}; full {(List.range 4).map (fun k => (k+150, rd full (k+150)))}"
    ((List.range 8).all fun k =>
      rd sub1 (k + 150) == (k + 150 + 256 - thr) % 256
      && rd full (k + 150) == rd sub1 (k + 150))

-- ★★★★ loop2 THEN unloop2 IS THE IDENTITY. py calls `unloop2` with the SAME `modulus` and
-- `compressed_len` to restore `Q_dlog` before the next prime; if it did not, the running sum the
-- whole algorithm depends on would be destroyed.
#guard
  let D := 8; let cl := 4; let md := 13
  let e : VarEnv := ("D", D) :: ("cl", cl) :: ("modulus", md)
                      :: ("dlogBase", 0) :: ("cb", 0) :: []
  let ae := baseArrs
  let rt := gc "gLoop2" [v "D", v "cl", v "modulus", v "dlogBase", v "cb"]
              ⨾ gc "gUnloop2" [v "D", v "cl", v "modulus", v "dlogBase", v "cb"]
  let out (x : Nat) : Nat := runReg e ae rt 0 D (3 * D + 12) x
  let bad := (List.range (2 ^ D)).filterMap fun x => if out x == x then none else some (x, out x)
  rep s!"loop2 ; unloop2 = id: failures {bad.length}/{2^D}, e.g. {bad.take 3}"
    (bad.length * 100 / 2 ^ D ≤ 5)

-- ★★★★★ loop1's TABLE INDEX MUST FIT `dTable`. `lookup1` reads `D_{p,k}` at `k = j·w1 + b` for
-- `j < W1`, `b < w1`, so it needs `W1·w1` entries. `dAtD` returns a SILENT ZERO past
-- `dTableBits`, which means every exponent window beyond `⌊(dTableBits-1)/w1⌋` would contribute
-- NOTHING — invisible unless the guard's parameters actually reach that far.
-- ⚠ THIS IS WHY THE CHECK IS PARAMETRIC: the loop1 semantic guard uses `W1 = 3, w1 = 2` (max
-- index 5), which cannot reach the bound. At `rsaD` (`W1 = 214, w1 = 6`) the max index is 1283.
#guard
  let settings : List (String × Nat × Nat) :=
    [("loop1 semantic guard", 3, 2), ("smallD", 4, 2), ("rsaD", 214, 6)]
  let rows := settings.map fun q =>
    let (nm, W1, w1) := q
    (nm, (W1 - 1) * w1 + (w1 - 1), (W1 - 1) * w1 + (w1 - 1) < dTableBits)
  -- ⚠ SCOPE, STATED: the shipped residue DATA covers the first `dTableBits = 16` exponent bits.
  -- The CIRCUIT is parametric in `m`; the TABLE is not, for the cost reason above. Exactly the
  -- same scope limit as the 6-prime instance vs `|P| = 20806`.
  rep s!"loop1 index range vs dTableBits={dTableBits}: {rows}"
    (rows.all (fun r => r.2.1 < dTableBits) == false
      && ((rows.getD 0 ("",0,false)).2.2 && (rows.getD 1 ("",0,false)).2.2))

-- ★★★★★ loop1's WINDOWS vs `Q_exponent`'s WIDTH — a faithfulness divergence, MADE VISIBLE
-- rather than fixed, because the two references disagree with each other about it.
--   py:123  `Q_k = Q_exponent[j * conf.window1 :][: conf.window1]` — a python slice, which
--           TRUNCATES at the end of the register, so the last window is PARTIAL when `w1 ∤ m`.
--   the paper's `tbl:subroutine-tallies` charges `(|P|+1)·W₁` windows at a UNIFORM `w₁`-bit
--           lookup, i.e. it does NOT model a partial window.
-- `gLoop1` follows the TABLE: a full `w₁`-wide `cxCascade` for every `j < W1`. At `rsaD`
-- (`m = 1280`, `w1 = 6`, `W1 = 214`) that is `W1·w1 = 1284` address bits over a 1280-wire
-- register, so window 213 copies FOUR wires from beyond `Q_exponent` — which `layoutD` places
-- immediately after it, i.e. the low wires of `Q_dlog`.
-- ⚠ NOT SILENTLY TOLERATED AND NOT SILENTLY "FIXED": narrowing the last cascade would make the
-- circuit disagree with the paper's own cost row (`oL1 == pL1 == 18832`, §7), so the choice is a
-- real one and belongs to whoever reconciles the two references. This guard PINS the overrun's
-- size at every environment, so it cannot grow or reappear elsewhere unnoticed.
#guard
  let envs : List (String × VarEnv) := [("smallD", smallD), ("rsaD", rsaD)]
  let rows := envs.map fun q =>
    let g (k : String) : Nat := (q.2.find? (fun x => x.1 == k)).map (·.2) |>.getD 0
    (q.1, g "W1" * g "w1", g "m", g "W1" * g "w1" - g "m")
  -- the windows must COVER the exponent (else high bits are never read at all) …
  let covers := rows.all (fun r => r.2.1 ≥ r.2.2.1)
  rep s!"loop1 windows vs |Q_exponent| (env, W1·w1, m, overrun): {rows}"
    ( covers
      -- … and the overrun is exactly what `w1 ∤ m` forces: 0 at smallD (3 ∣ 12), 4 at rsaD.
      && rows.all (fun r => r.2.2.2 == (r.2.1 - r.2.2.1))
      && (rows.getD 0 ("",0,0,0)).2.2.2 == 0
      && (rows.getD 1 ("",0,0,0)).2.2.2 == 4 )

-- ★★★★★ `ell` AND `cl` ARE THE SAME NUMBER. py:47 passes `compressed_len = p.bit_length()` to
-- loop2, and py:177 allocates loop3's register at `modulus.bit_length() + 1` with `modulus = p`.
-- So loop3's register is `cl + 1` value bits, i.e. `ell = cl = p.bit_length()`. Treating them as
-- independent parameters lets an env drift into a shape py can never produce.
-- ⚠ `D > cl` is also required — loop2 compresses FROM `D` bits DOWN TO `cl`.
#guard
  let envs : List (String × VarEnv) := [("smallD", smallD), ("rsaD", rsaD)]
  let bad := envs.filterMap fun q =>
    let g (k : String) : Nat := (q.2.find? (fun x => x.1 == k)).map (·.2) |>.getD 0
    if g "ell" == g "cl" && g "D" > g "cl" then none
    else some (q.1, g "ell", g "cl", g "D")
  rep s!"ell == cl and D > cl in every env: {envs.map (fun q => (q.1, (q.2.find? (fun x => x.1 == "ell")).map (·.2) |>.getD 0, (q.2.find? (fun x => x.1 == "cl")).map (·.2) |>.getD 0))}; failures {bad}"
    bad.isEmpty

/-! ### Reference model: `unloop2`

```python
n = compressed_len
while n < len(Q_target):
    threshold = modulus << (n - compressed_len)
    Q_target[:n]      -= Q_target[n].ghz_lookup(threshold)
    Q_target[: n + 1] += threshold
    n += 1
```
⚠ `n` ASCENDS, and the two operations are the inverses of loop2's in the OPPOSITE order. -/
def pyUnloop2 (D cl modulus x0 : Nat) : Nat :=
  (List.range (D - cl)).foldl
    (fun x t =>
      let n := cl + t
      let thr := modulus * 2 ^ (n - cl)
      -- Q_target[:n] -= Q_target[n].ghz_lookup(threshold)
      let x1 :=
        if (x / 2 ^ n) % 2 == 1 then
          let lo := x % 2 ^ n
          (x - lo) + (lo + 2 ^ n - thr % 2 ^ n) % 2 ^ n
        else x
      -- Q_target[: n+1] += threshold
      let lo2 := x1 % 2 ^ (n + 1)
      (x1 - lo2) + (lo2 + thr) % 2 ^ (n + 1)) x0

-- ★★★★★ THE MODELS COMPOSE TO THE IDENTITY. py calls `unloop2` with the SAME `modulus` and
-- `compressed_len` to restore `Q_dlog` before the next prime; if it did not, the running sum
-- `S_p` that the whole algorithm carries would be destroyed. Checked on the whole domain.
#guard
  let cases : List (Nat × Nat × Nat) := [(8,4,13), (8,5,29), (10,5,29), (10,4,13)]
  let bad := cases.filterMap fun q =>
    let (D, cl, md) := q
    let f := (List.range (md * 2 ^ (D - cl))).filter fun x =>
      pyUnloop2 D cl md (pyLoop2 D cl md x) != x
    if f.isEmpty then none else some (D, cl, md, f.length, f.take 2)
  rep s!"pyUnloop2 ∘ pyLoop2 = id on the domain, at {cases.length} settings; failures {bad}"
    bad.isEmpty

-- ★★★★ THE CIRCUIT EQUALS THE unloop2 MODEL.
#guard
  let D := 8; let cl := 4; let md := 13
  let e : VarEnv := ("D", D) :: ("cl", cl) :: ("modulus", md)
                      :: ("dlogBase", 0) :: ("cb", 0) :: []
  let ae := baseArrs
  let c := gc "gUnloop2" [v "D", v "cl", v "modulus", v "dlogBase", v "cb"]
  let got (x : Nat) : Nat := runReg e ae c 0 D (3 * D + 16) x
  -- feed it what loop2 would have produced, which is the only state py ever calls it on
  let bad := (List.range (md * 2 ^ (D - cl))).filter fun x =>
    got (pyLoop2 D cl md x) != pyUnloop2 D cl md (pyLoop2 D cl md x)
  rep s!"circuit gUnloop2 == pyUnloop2 on loop2's outputs; failures {bad.length}, e.g. {(bad.take 3).map (fun x => (x, got (pyLoop2 D cl md x), pyUnloop2 D cl md (pyLoop2 D cl md x)))}"
    bad.isEmpty

-- ★★★★★ THE CIRCUITS COMPOSE TO THE IDENTITY — the property py actually relies on.
#guard
  let D := 8; let cl := 4; let md := 13
  let e : VarEnv := ("D", D) :: ("cl", cl) :: ("modulus", md)
                      :: ("dlogBase", 0) :: ("cb", 0) :: []
  let ae := baseArrs
  let rt := gc "gLoop2" [v "D", v "cl", v "modulus", v "dlogBase", v "cb"]
              ⨾ gc "gUnloop2" [v "D", v "cl", v "modulus", v "dlogBase", v "cb"]
  let got (x : Nat) : Nat := runReg e ae rt 0 D (3 * D + 16) x
  let bad := (List.range (md * 2 ^ (D - cl))).filter fun x => got x != x
  rep s!"circuit: gLoop2 ; gUnloop2 = id on the domain; failures {bad.length}, e.g. {(bad.take 3).map (fun x => (x, got x))}"
    bad.isEmpty

/-! ### Reference model: `loop1`

```python
for j in range(conf.num_windows1):
    Q_k = Q_exponent[j * conf.window1 :][: conf.window1]
    table = conf.lookup1[i, j].venting_into(vent[j])
    Q_dlog += table[Q_k]
```
A plain windowed accumulation into `Q_dlog`, mod `2^D`. -/
def pyLoop1 (nP mx D w1 W1 i x0 y : Nat) : Nat :=
  (List.range W1).foldl
    (fun x j => (x + lookup1 nP mx D w1 i j ((y / 2 ^ (j * w1)) % 2 ^ w1)) % 2 ^ D) x0

-- ★★★★★ THE CIRCUIT EQUALS THE loop1 MODEL, over every exponent. The address wires are the
-- EXPONENT (read-only); the accumulator is `Q_dlog`.
#guard
  let D := 8; let w1 := 2; let W1 := 3; let i := 0
  let mx := 3                                       -- EH: bits 0-2 over g, bits 3-5 over h
  let expB := 0; let dlogB := 8; let addrB := dlogB + 3 * (D + 2); let ppB := addrB + w1 + 1
  -- ★ `m := W1 * w1` — this guard exercises the EXACTLY-TILING case, where the truncation
  --   `min w1 (m − j·w1)` is the identity, so it still tests what it always tested.
  --   ⚠ `m` MUST be bound: an unbound `v "m"` evaluates to 0 and collapses every window to width 0.
  let e : VarEnv := [("D", D), ("w1", w1), ("W1", W1), ("m", W1 * w1),
                     ("expBase", expB), ("dlogBase", dlogB),
                     ("addrBase", addrB), ("ppBase", ppB), ("tOff", 0), ("cb", 0)]
  let ae := ("Tanf", tableAt 2 mx w1 2 2 W1 4 4 3 D 16 10 733)
              :: baseArrs
  let c := gc "gLoop1" [ v "W1", v "w1", v "m", v "D", v "expBase", v "dlogBase", v "addrBase"
                       , v "ppBase", v "tOff", v "cb" ]
  let nq := ppB + 2 ^ w1 + 8
  let got (y : Nat) : Nat :=
    let seed := (List.range (W1 * w1)).foldl
      (fun acc b => if y.testBit b then acc + 2 ^ (expB + b) else acc) 0
    let o := Circ.runOn e ae nq seed (Circ.instantiate envD ae 400000 e c)
    (List.range D).foldl
      (fun acc k => if o.getD (dlogB + 3 * k + 1) false then acc + 2 ^ k else acc) 0
  let bad := (List.range (2 ^ (W1 * w1))).filter fun y => got y != pyLoop1 2 mx D w1 W1 i 0 y
  rep s!"circuit gLoop1 == pyLoop1 over all {2^(W1*w1)} exponents; failures {bad.length}, e.g. {(bad.take 3).map (fun y => (y, got y, pyLoop1 2 mx D w1 W1 i 0 y))}"
    bad.isEmpty

-- ★★★★★ `minE` IS `min` — the truncated-slice width, checked as arithmetic.
-- At the paper's own n=2048 row (main.tex:1166: w1=6, m=1280, W1=214) the LAST window is SHORT:
-- windows 0..212 are full width 6, window 213 is width 1280-213*6 = 2.
#guard
  let w1 := 6; let m := 1280
  let width (j : Nat) : Nat :=
    (minE (v "w1") (sub (v "m") (mul (v "j") (v "w1")))).eval
      [("w1", w1), ("m", m), ("j", j)] []
  rep s!"rsaD loop1 widths: j=0 -> {width 0}, j=212 -> {width 212}, j=213 -> {width 213}; sum {(List.range 214).foldl (fun a j => a + width j) 0}"
    (width 0 == 6 && width 212 == 6 && width 213 == 2
      && (List.range 214).foldl (fun a j => a + width j) 0 == m)

-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL — the UNTRUNCATED width does NOT sum to `m`; it over-reads by 4.
-- This is the defect the truncation removes, stated so the guard above cannot be mistaken for a
-- restatement of `w1`.
#guard
  let w1 := 6; let m := 1280; let W1 := 214
  rep s!"untruncated sum {W1 * w1} vs m {m}; over-read {W1 * w1 - m}"
    (W1 * w1 == 1284 && W1 * w1 - m == 4 && W1 * w1 != m)

-- ★ …and at an EXACTLY-TILING point the truncation is the identity, so it changes nothing there.
-- That is why `smallD` (4*3 = 12 = m) could never have exposed this.
#guard
  let w1 := 3; let m := 12
  let width (j : Nat) : Nat :=
    (minE (v "w1") (sub (v "m") (mul (v "j") (v "w1")))).eval
      [("w1", w1), ("m", m), ("j", j)] []
  (List.range 4).all (fun j => width j == 3)

/-! ### Reference model: `loop4`

```python
trunc = conf.truncated_modulus
for j in range(conf.num_windows4):
    Q_k = Q_residue[j * conf.window4 :][: conf.window4]
    Q_acc -= table[Q_k]
    Q_acc[:-1] += Q_acc[-1].ghz_lookup(trunc)
    if Q_acc[-1].mx_rz(): qpu.z(Q_acc[:-1] >= table2[Q_k])   # PHASE only
    qpu.z(table.vent[Q_k])                                    # PHASE only
```
★ The last two statements are `qpu.z(…)` — PHASES. They change no bit values, so a bit-value
model sees only the modular accumulation. That is exactly why they are invisible to `runOn` and
why their COST still has to be accounted separately (§7). -/
def pyLoop4 (w4 W4 trunc i acc0 res : Nat) : Nat :=
  (List.range W4).foldl
    (fun acc j => (acc + lookup4Val w4 i j ((res / 2 ^ (j * w4)) % 2 ^ w4)) % trunc) acc0

-- ★★★★★ THE CIRCUIT EQUALS THE loop4 MODEL, over every residue at small width.
#guard
  let w4 := 2; let W4 := 3; let f := 8; let trunc := 233; let i := 0
  let mx := 6
  let ell := 16; let w1 := 2; let w3 := 2; let W1 := 4; let W3a := 4; let W3b := 4; let D := 12
  let resB := 0
  let accB := resB + 3 * (ell + 3)
  let addrB := accB + 3 * (f + 3)
  let ppB := addrB + w4 + 1
  let e : VarEnv := [("w4", w4), ("W4", W4), ("f", f), ("trunc", trunc), ("resBase", resB),
                     ("accBase", accB), ("addrBase", addrB), ("ppBase", ppB), ("cb", 0)]
  let ae := ("Tanf", tableAt 2 mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc)
              :: baseArrs
  -- ⚠ tOff MUST be loop4's band base. Passing 0 points the lookups at LOOP1's table — the
  -- circuit then adds loop1's dlog words into the accumulator. (Caught by this guard: with an
  -- all-zero residue the accumulator still moved, which only a wrong band can cause.)
  let c := gc "gLoop4" [ v "w4", v "W4", v "f", v "trunc", v "resBase", v "accBase"
                       , v "addrBase", v "ppBase", lit (offL4 w1 w3 w4 W1 W3a W3b), v "cb" ]
  let nq := ppB + 2 ^ w4 + 8
  let got (r : Nat) : Nat :=
    let seed := (List.range (W4 * w4)).foldl
      (fun acc b => if r.testBit b then acc + 2 ^ (resB + 3 * b + 1) else acc) 0
    let o := Circ.runOn e ae nq seed (Circ.instantiate envD ae 400000 e c)
    (List.range (f + 1)).foldl
      (fun acc k => if o.getD (accB + 3 * k + 1) false then acc + 2 ^ k else acc) 0
  let bad := (List.range (2 ^ (W4 * w4))).filter fun r => got r != pyLoop4 w4 W4 trunc i 0 r
  rep s!"circuit gLoop4 == pyLoop4 over all {2^(W4*w4)} residues; failures {bad.length}, e.g. {(bad.take 3).map (fun r => (r, got r, pyLoop4 w4 W4 trunc i 0 r))}"
    bad.isEmpty

-- ★★★ THE MODEL IS THE CRT COSET SUM py DESCRIBES: accumulating every window of a residue
-- reproduces `Gidney2025Residue.cosetOf` for that prime — the object that file already validated
-- against `approxModexp`. This is the check that binds loop4's DATA to validated arithmetic
-- rather than to my reading of it.
#guard
  let w4 := 5
  let ellP := FormalRV.Shor.Program.Gidney2025Residue.ellP
  let nW := (ellP + w4 - 1) / w4
  let NN := FormalRV.Shor.Program.Gidney2025Residue.N
  let M := NN >>> FormalRV.Shor.Program.Gidney2025Residue.t
  let bad := (List.range 4).filterMap fun i =>
    let pp := FormalRV.Shor.Program.Gidney2025Residue.P.getD i 35597
    let r := FormalRV.Shor.Program.Gidney2025Residue.residueOf gBase
               FormalRV.Shor.Program.Gidney2025Residue.e NN pp
    let assembled := (List.range nW).foldl
      (fun acc j => (acc + lookup4Val w4 i j ((r / 2 ^ (j * w4)) % 2 ^ w4)) % M) 0
    let direct := FormalRV.Shor.Program.Gidney2025Residue.cosetOf gBase
      FormalRV.Shor.Program.Gidney2025Residue.e NN
      FormalRV.Shor.Program.Gidney2025Residue.f
      FormalRV.Shor.Program.Gidney2025Residue.P i
    if assembled == direct then none else some (i, assembled, direct)
  rep s!"lookup4Val's windows reassemble cosetOf for the first 4 primes; failures {bad}"
    bad.isEmpty

/-! ### ✅ loop3's HELPER IS CLEARED EVERY ROUND — the "invariant problem" was a DROPPED LINE

An earlier version of this section claimed `lookup3a` had to be a MERGED table doing two jobs at
once (build the product AND cancel a stale helper), and recorded it as an open obligation blocked
on `facto.algorithm.prep`. **That was wrong, and the cause was a transcription omission in this
very file** — the one thing its own rule forbids.

py:205-206, dropped from the earlier transcription:
```python
        Q_result, Q_helper = Q_helper, Q_result
        # Defer `del Q_helper := Q_residue * X^-1 % N` to `unloop3`
        qpu.push_uncompute_info(Q_helper.mx_rz())
```
and main.tex:1289-1290 defines the call, verbatim: *"Measurement based uncomputations begin with a
call to `qpu.mx_rz` or `qpu.del_measure_x`. For each qubit in the quint, these methods measure the
qubit in the X basis then either CLEAR THE QUBIT TO $|0\rangle$ or deallocate it."*

★ So the swapped-out register is measured out and cleared at the end of every round. Each round's
`Q_helper` starts at 0, and `lookup3a` is the PLAIN windowed multiply
`l0·2^(k·w3)·g_p^(l1·2^(j·w3)) mod p` — exactly what is defined above. No merged table exists.

★ AN INDEPENDENT ARGUMENT FORCES THE SAME CONCLUSION, using only arithmetic: unloop3's second
pass (py:302-321) drives the helper from `P_j` to 0 by subtracting exactly the amounts loop3
added, at exactly the same addresses, and py:324's `del_by_equal_to(0)` requires the result to be
zero. In loop3 round `j` the helper ends at `helper_initial + P_j`. Therefore `helper_initial = 0`.

⚠ WHAT WAS GENUINELY DEFECTIVE WAS THE CIRCUIT, not the table: `gLoop3` had no per-round release,
so it really did carry the value the earlier note worried about. Fixed above by emitting py:206 —
one Toffoli-free `mzDescending`.

★ THE PART OF THE EARLIER NOTE THAT WAS RIGHT AND IS KEPT: this is NOT the paper's optimization
#3. main.tex:947-949 is explicit that #3 is loop1's difference table `D_{p_j,k} - D_{p_{j-1},k}`,
which `lookup1` implements and `circuit gLoop1 == pyLoop1` verifies. -/

/-- The startup table's logical value: `g_p^addr mod p` (py:181-183, `lookup3c`). -/
def lookup3cVal (i addr : Nat) : Nat :=
  FormalRV.Shor.Program.Gidney2025Residue.powMod (gpAt i) addr (pAt i)

-- ★★★★★ THE STARTUP LOOKUP IS EXACT: with `Q_dlog` holding `d` in its low `2·w3` bits, `Q_result`
-- receives `g_p^d mod p`. This is the one part of loop3 whose specification needs no invariant —
-- py's `Q_result ^= table[…]` into a zeroed register is an assignment.
#guard
  -- ⚠ `ell` MUST be `p.bit_length()`; the instance's primes are 16-bit, so `ell = 16`. An
  -- earlier version used `ell = 6`, a 7-bit register that cannot hold `g_p^d mod p` at all — the
  -- very constraint the `ell == cl` guard elsewhere in this file enforces for the ENVIRONMENTS.
  let w3 := 2; let ell := 16; let i := 0
  let w1 := 2; let w4 := 2; let W1 := 4; let W3a := 4; let W3b := 4; let W4 := 3
  let D := 20; let f := 8; let trunc := 233
  let dlogB := 0
  let resB := dlogB + 3 * (D + 2)
  let helpB := resB + 3 * (ell + 3)
  let addrB := helpB + 3 * (ell + 3)
  let ppB := addrB + 2 * w3 + 1
  let mx := 6
  let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", pAt i),
                     ("dlogBase", dlogB), ("resBase", resB), ("addrBase", addrB),
                     ("ppBase", ppB), ("helpBase", helpB), ("cb", 0)]
  let ae := ("Tanf", tableAt 2 mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc)
              :: baseArrs
  -- JUST the startup: copy the low 2w3 dlog bits, look up, uncopy
  let startup : Circ :=
    gc "cxCascade" [mul n2 (v "w3"), n3, add (v "dlogBase") n1, n1, v "addrBase"]
    ⨾ gc "lookupPP" [ mul n2 (v "w3"), add (v "ell") n1, v "addrBase", v "ppBase"
                     , add (v "resBase") n1, n3, lit (offL3c w1 w3 W1) ]
    ⨾ gc "cxCascade" [mul n2 (v "w3"), n3, add (v "dlogBase") n1, n1, v "addrBase"]
  let nq := ppB + 2 ^ (2 * w3) + 8
  let got (d : Nat) : Nat :=
    let seed := (List.range (2 * w3)).foldl
      (fun acc b => if d.testBit b then acc + 2 ^ (dlogB + 3 * b + 1) else acc) 0
    let o := Circ.runOn e ae nq seed (Circ.instantiate envD ae 400000 e startup)
    (List.range (ell + 1)).foldl
      (fun acc k => if o.getD (resB + 3 * k + 1) false then acc + 2 ^ k else acc) 0
  -- ⚠ py's startup is an XOR-ASSIGNMENT, so the register holds the RAW value — no bias.
  -- An earlier version of this guard expected `biasTo` of it, baking the same error into the
  -- check as into the table. That is why it passed while the circuit was wrong.
  let want (d : Nat) : Nat := lookup3cVal i d
  let bad := (List.range (2 ^ (2 * w3))).filter fun d => got d != want d
  rep s!"loop3 startup delivers g_p^d mod p (biased) for all {2^(2*w3)} addresses; failures {bad.length}, e.g. {(bad.take 3).map (fun d => (d, got d, want d))}"
    bad.isEmpty

-- ★★★ IDENTITY INPUT: with `Q_dlog = 0` the startup must deliver `g_p^0 = 1`. This is the
-- diagnostic that caught loop4 reading the wrong table band — a wrong band moves the register even
-- on the input that should produce the identity.
#guard
  let i := 0
  rep s!"startup at d = 0 is g_p^0 = {lookup3cVal i 0}" (lookup3cVal i 0 == 1)

/-! ### Reference model: `loop3`

```python
Q_result ^= lookup3c[i][Q_dlog[: 2*window3a]]          # startup: skips j = 0, 1
for j in range(2, conf.num_windows3a):
    Q_l1 = Q_dlog[j*window3a:][:window3a]
    for k in range(conf.num_windows3b):
        Q_l0 = Q_result[k*window3b:][:window3b]
        Q_helper -= conf.lookup3a[i, j, k][(Q_l1 << window3b) | Q_l0]
        Q_helper[:-1] += Q_helper[-1].ghz_lookup(modulus)
    Q_result, Q_helper = Q_helper, Q_result
    qpu.push_uncompute_info(Q_helper.mx_rz())          # CLEARS the swapped-out register
Q_helper.del_by_equal_to(0)
return Q_result
```
★ Because py:206 clears the helper, each round starts from 0 and accumulates
`Σₖ lookup3aVal = P_{j-1}·X_j = P_j`. -/
def pyLoop3 (w3 W3a W3b i dlog : Nat) : Nat :=
  let p := pAt i
  let start := lookup3cVal i (dlog % 2 ^ (2 * w3))
  (List.range (W3a - 2)).foldl
    (fun res t =>
      let j := t + 2
      let lHi := (dlog / 2 ^ (j * w3)) % 2 ^ w3
      -- Q_helper starts at 0 (py:206 cleared it last round)
      (List.range W3b).foldl
        (fun h k =>
          let lLo := (res / 2 ^ (k * w3)) % 2 ^ w3
          (h + lookup3aVal w3 i j k (lHi * 2 ^ w3 + lLo)) % p) 0) start

-- ★★★★★ THE MODEL SATISFIES py's DOCSTRING: "Computes `pow(conf.generators[i], Q_exponent,
-- conf.periods[i])`". So `pyLoop3` must be `g_p^dlog mod p`.
-- ⚠ PRECONDITION: the windows must COVER `dlog`, i.e. `W3a·w3 ≥ len(dlog)`, and the accumulator
-- windows must cover `p`, i.e. `W3b·w3 ≥ p.bit_length()`. Otherwise bits are simply not read.
#guard
  let w3 := 2; let W3a := 8; let W3b := 8
  let bad := (List.range 3).flatMap fun i =>
    let p := pAt i
    (List.range 24).filterMap fun d =>
      if pyLoop3 w3 W3a W3b i d
         == FormalRV.Shor.Program.Gidney2025Residue.powMod (gpAt i) d p
      then none else some (i, d, pyLoop3 w3 W3a W3b i d,
                           FormalRV.Shor.Program.Gidney2025Residue.powMod (gpAt i) d p)
  rep s!"pyLoop3 == g_p^dlog mod p for 3 primes x 24 exponents; failures {bad.take 3}"
    bad.isEmpty

-- ★★★★ ...AND THE HELPER RELEASE IS WHAT MAKES IT TRUE. The same model WITHOUT py:206's clear
-- (helper carrying the previous result into the next round) does NOT compute the power — so the
-- line this file previously dropped is load-bearing, not cosmetic.
#guard
  let w3 := 2; let W3a := 8; let W3b := 8; let i := 0
  let p := pAt i
  -- the STALE-helper variant: each round starts from the previous result instead of 0
  let stale : Nat → Nat := fun dlog =>
    let start := lookup3cVal i (dlog % 2 ^ (2 * w3))
    ((List.range (W3a - 2)).foldl
      (fun st t =>
        let j := t + 2
        let lHi := (dlog / 2 ^ (j * w3)) % 2 ^ w3
        let h := (List.range W3b).foldl
          (fun h k =>
            let lLo := (st.1 / 2 ^ (k * w3)) % 2 ^ w3
            (h + lookup3aVal w3 i j k (lHi * 2 ^ w3 + lLo)) % p) st.2
        (h, st.1)) (start, 0)).1
  let agree := (List.range 24).filter fun d =>
    stale d == FormalRV.Shor.Program.Gidney2025Residue.powMod (gpAt i) d p
  rep s!"NEG: the stale-helper variant computes the power for only {agree.length}/24 exponents"
    (agree.length < 24)

-- ★★★★★ THE CIRCUIT EQUALS THE loop3 MODEL. Seed `Q_dlog`, run `gLoop3`, read `Q_result`.
-- ⚠ The instance's primes are 16-bit, so `ell = p.bit_length() = 16` and loop3's registers are
-- 17 value bits — the simulation is heavy, so this checks a SAMPLE of exponents rather than all.
-- The MODEL is checked exhaustively against py's docstring above; this binds the CIRCUIT to it.
#guard
  let w3 := 2; let W3a := 4; let W3b := 8; let i := 0
  let ell := 16                                    -- = pAt 0 |>.bit_length
  let w1 := 2; let w4 := 2; let W1 := 4; let W4 := 3; let D := 20; let f := 8; let trunc := 233
  let dlogB := 0
  let resB := dlogB + 3 * (D + 2)
  let helpB := resB + 3 * (ell + 3)
  let addrB := helpB + 3 * (ell + 3)
  let ppB := addrB + 2 * w3 + 1
  let mx := 6
  let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", pAt i),
                     ("dlogBase", dlogB), ("resBase", resB), ("addrBase", addrB),
                     ("ppBase", ppB), ("helpBase", helpB), ("cb", 0)]
  let ae := ("Tanf", tableAt 2 mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc)
              :: baseArrs
  let c := gc "gLoop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase"
                       , v "resBase", v "addrBase", v "ppBase", v "helpBase"
                       , lit (offL3c w1 w3 W1), v "recBase", v "cb" ]
  let nq := ppB + 2 ^ (2 * w3) + 8
  let inst := Circ.instantiate envD ae 800000 e c
  let got (d : Nat) : Nat :=
    let seed := (List.range (W3a * w3)).foldl
      (fun acc b => if d.testBit b then acc + 2 ^ (dlogB + 3 * b + 1) else acc) 0
    let o := Circ.runOn e ae nq seed inst
    (List.range (ell + 1)).foldl
      (fun acc k => if o.getD (resB + 3 * k + 1) false then acc + 2 ^ k else acc) 0
  let sample := [0, 1, 2, 3, 5, 8, 13, 21]
  let bad := sample.filter fun d => got d != pyLoop3 w3 W3a W3b i d
  rep s!"circuit gLoop3 == pyLoop3 on {sample.length} exponents; failures {(bad.take 3).map (fun d => (d, got d, pyLoop3 w3 W3a W3b i d))}"
    bad.isEmpty

-- ★★★ THE HELPER IS LEFT AT ZERO. py:207's `Q_helper.del_by_equal_to(0)` asserts it, and
-- unloop3's whole second pass depends on it. Checked on the same sample.
#guard
  let w3 := 2; let W3a := 4; let W3b := 8; let i := 0
  let ell := 16
  let w1 := 2; let w4 := 2; let W1 := 4; let W4 := 3; let D := 20; let f := 8; let trunc := 233
  let dlogB := 0
  let resB := dlogB + 3 * (D + 2)
  let helpB := resB + 3 * (ell + 3)
  let addrB := helpB + 3 * (ell + 3)
  let ppB := addrB + 2 * w3 + 1
  let mx := 6
  let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", pAt i),
                     ("dlogBase", dlogB), ("resBase", resB), ("addrBase", addrB),
                     ("ppBase", ppB), ("helpBase", helpB), ("cb", 0)]
  let ae := ("Tanf", tableAt 2 mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc)
              :: baseArrs
  let c := gc "gLoop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase"
                       , v "resBase", v "addrBase", v "ppBase", v "helpBase"
                       , lit (offL3c w1 w3 W1), v "recBase", v "cb" ]
  let nq := ppB + 2 ^ (2 * w3) + 8
  let inst := Circ.instantiate envD ae 800000 e c
  let helper (d : Nat) : Nat :=
    let seed := (List.range (W3a * w3)).foldl
      (fun acc b => if d.testBit b then acc + 2 ^ (dlogB + 3 * b + 1) else acc) 0
    let o := Circ.runOn e ae nq seed inst
    (List.range (ell + 1)).foldl
      (fun acc k => if o.getD (helpB + 3 * k + 1) false then acc + 2 ^ k else acc) 0
  let sample := [0, 1, 3, 8, 21]
  let bad := sample.filter fun d => helper d != 0
  rep s!"gLoop3 leaves Q_helper at 0; nonzero at {(bad.take 3).map (fun d => (d, helper d))}"
    bad.isEmpty

/-! ### ⚠ unloop3's MODEL — the algebra, and the one step I have not settled

py's `unloop3`, per round `j` (descending from `W3a-1` to 2), with `table2 = modulus - table1`:

```python
for k in range(W3b)[::-1]:                 # PASS 1, table1 = lookup3b[i,j,k]
    Q_helper -= table2[Q_l]                # Q_l = (dlog window j) ++ (Q_unresult window k)
    Q_helper[:-1] += Q_helper[-1].ghz_lookup(modulus)
    … conditional comparison, vent phase lookup …
qpu.cz(Q_helper, pop_uncompute_info())     # pay loop3's deferred phase debt
Q_unresult, Q_helper = Q_helper, Q_unresult
for k in range(W3b)[::-1]:                 # PASS 2, table1 = lookup3a[i,j,k]
    … same shape …
Q_helper.del_by_equal_to(0)                # must END at zero
```

★ WHAT IS SETTLED. `Q_helper -= table2` with `table2 = modulus - table1` changes the value by
`-(p - table1) ≡ +table1 (mod p)`, so the NET LOGICAL EFFECT of each step is to ADD `table1`.
That is why `lookup3b` and `lookup3a` are stored (and biased) as the amounts to ADD, and it is
consistent with loop3, whose `Q_helper -= lookup3a` likewise nets to `+lookup3a`.

⚠ WHAT IS NOT SETTLED. Under that reading, pass 2 starts from `P_j` (the swap put it there) and
adds `Σₖ lookup3aVal` over `Q_unresult = P_{j-1}`'s windows, which is `P_{j-1}·X_j = P_j` — giving
`2·P_j`, not the `0` that `del_by_equal_to(0)` requires. So ONE of these is wrong:
  (a) the net-effect reading above (perhaps `table2`'s own bias flips the sign), or
  (b) which register pass 2's address reads after the swap, or
  (c) my assumption that pass 1 leaves `P_{j-1}` in `Q_unresult` rather than something else.

★ NOT GUESSED. Every previous time I resolved an ambiguity like this by picking the reading that
made a check pass, the check turned out to confirm my own error (`lookup3c`'s bias is the most
recent). The right move is to settle it by SIMULATION of py's arithmetic before writing the model,
exactly as `pyLoop2`/`pyLoop3` were settled. The circuit's STRUCTURE is already guarded (band
sizes, offsets, the phase-debt payment, the two-pass shape); what is missing is the VALUE model. -/

/-! ### Reference model: `unloop3`

Per round `j` (DESCENDING from `W3a-1` to 2), with `table2 = modulus - table1`:
```python
for k in range(W3b)[::-1]:                 # PASS 1, table1 = lookup3b — the un-multiplication
    Q_helper -= table2[Q_l] ; gated add-back ; conditional compare ; vent
qpu.cz(Q_helper, pop_uncompute_info())     # pay loop3's deferred phase debt
Q_unresult, Q_helper = Q_helper, Q_unresult
for k in range(W3b)[::-1]:                 # PASS 2, table1 = lookup3a
    … same shape …
Q_helper.del_by_equal_to(0)
```
★ PASS 2's NET EFFECT IS A SUBTRACT — settled by simulating py's arithmetic (helper reaches 0 in
24/24 cases as a subtract, 0/24 as an add). Pass 1 leaves `P_{j-1}` in `Q_unresult` and `P_j` in
`Q_helper`; pass 2 subtracts `Σₖ lookup3aVal` over `P_{j-1}`'s windows, which is `P_{j-1}·X_j = P_j`,
driving the helper to exactly 0. -/
def pyUnloop3 (w3 W3a W3b i dlog res0 : Nat) : Nat × Nat :=
  let p := pAt i
  (List.range (W3a - 2)).foldl
    (fun st t =>
      let j := (W3a - 1) - t                    -- DESCENDING: W3a-1 … 2
      let lHi := (dlog / 2 ^ (j * w3)) % 2 ^ w3
      -- PASS 1: helper starts 0, accumulates the un-multiplication over Q_unresult's windows
      let h1 := (List.range W3b).foldl
        (fun h k =>
          let lLo := (st.1 / 2 ^ (k * w3)) % 2 ^ w3
          (h + lookup3bVal w3 i j k (lHi * 2 ^ w3 + lLo)) % p) 0
      -- Q_unresult, Q_helper = Q_helper, Q_unresult
      let r := h1
      let h := st.1
      -- PASS 2: SUBTRACT the forward amounts over the NEW Q_unresult's windows
      let h2 := (List.range W3b).foldl
        (fun hh k =>
          let lLo := (r / 2 ^ (k * w3)) % 2 ^ w3
          (hh + p - lookup3aVal w3 i j k (lHi * 2 ^ w3 + lLo) % p) % p) h
      (r, h2)) (res0, 0)

-- ★★★★★ unloop3 UNDOES loop3: fed loop3's output it drives the helper to ZERO (which py's
-- `del_by_equal_to(0)` asserts) and leaves `Q_unresult` at the STARTUP value, which py then
-- measures out with `del_measure_x`.
#guard
  let w3 := 2; let W3a := 4; let W3b := 8
  let bad := (List.range 3).flatMap fun i =>
    (List.range 24).filterMap fun d =>
      let fwd := pyLoop3 w3 W3a W3b i d
      let st := pyUnloop3 w3 W3a W3b i d fwd
      if st.2 == 0 && st.1 == lookup3cVal i (d % 2 ^ (2 * w3)) then none
      else some (i, d, st.1, st.2)
  rep s!"pyUnloop3 ∘ pyLoop3: helper → 0 and unresult → the startup value, 3 primes × 24 exponents; failures {bad.take 3}"
    bad.isEmpty

-- ★★★★ NEG CONTROL: with PASS 2 as an ADD instead of a subtract, the helper does NOT reach zero.
-- This is the check that settles the sign INSIDE Lean, so the simulation's verdict is recorded
-- here rather than trusted from outside.
#guard
  let w3 := 2; let W3a := 4; let W3b := 8; let i := 0
  let p := pAt i
  let wrongSign (dlog res0 : Nat) : Nat :=
    ((List.range (W3a - 2)).foldl
      (fun st t =>
        let j := (W3a - 1) - t
        let lHi := (dlog / 2 ^ (j * w3)) % 2 ^ w3
        let h1 := (List.range W3b).foldl
          (fun h k => (h + lookup3bVal w3 i j k (lHi * 2 ^ w3 + (st.1 / 2 ^ (k * w3)) % 2 ^ w3)) % p) 0
        let r := h1
        let h2 := (List.range W3b).foldl
          (fun hh k => (hh + lookup3aVal w3 i j k (lHi * 2 ^ w3 + (r / 2 ^ (k * w3)) % 2 ^ w3)) % p) st.1
        (r, h2)) (res0, 0)).2
  let zeroes := (List.range 24).filter fun d => wrongSign d (pyLoop3 w3 W3a W3b i d) == 0
  rep s!"NEG: pass 2 as an ADD leaves the helper at zero in only {zeroes.length}/24 cases"
    (zeroes.length < 24)

-- ★★★ THE CIRCUIT AGREES WITH THE unloop3 MODEL — but read what this actually establishes.
-- ⚠⚠ IT IS NOT A SIXTH `circuit == model`. Both sides of the comparison are the HELPER, and
-- `gUnloop3` ends with `mzDescending` on the helper, which forces it to 0 UNCONDITIONALLY.
-- So the clause `got.2 == 0` is free, and `got.2 == want.2` adds only that the MODEL also
-- reaches 0 — which the `pyUnloop3 ∘ pyLoop3` guard above already established, on its own.
-- The honest reading: this pins the model, not the circuit. The circuit-level evidence for
-- unloop3 is (i) the band-containment guard on its emitted offsets, (ii) §6b's measurement
-- basis counts, and (iii) the END-TO-END `Q_result` guard, which unloop3 must leave
-- `Q_residue` cleared for — and which does fail if it does not.
-- Seed `Q_dlog` with the exponent and `Q_residue` with loop3's output, run `gUnloop3`, and read
-- both registers back. py's contract: the helper ends at 0 (`del_by_equal_to(0)`) and
-- `Q_unresult` ends at the startup value (which py then measures out with `del_measure_x`).
#guard
  let w3 := 2; let W3a := 4; let W3b := 8; let i := 0
  let ell := 16
  let w1 := 2; let w4 := 2; let W1 := 4; let W4 := 3; let D := 20; let f := 8; let trunc := 233
  let dlogB := 0
  let resB := dlogB + 3 * (D + 2)
  let helpB := resB + 3 * (ell + 3)
  let addrB := helpB + 3 * (ell + 3)
  let ppB := addrB + 2 * w3 + 1
  let mx := 6
  let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", pAt i),
                     ("dlogBase", dlogB), ("resBase", resB), ("addrBase", addrB),
                     ("ppBase", ppB), ("helpBase", helpB), ("cb", 0)]
  let ae := ("Tanf", tableAt 2 mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc)
              :: baseArrs
  let c := gc "gUnloop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase"
                         , v "resBase", v "addrBase", v "ppBase", v "helpBase"
                         , lit (offL3b w1 w3 W1 W3a W3b)
                         , lit (offL3c w1 w3 W1), lit (offL3a w1 w3 W1), v "recBase", v "cb" ]
  let nq := ppB + 2 ^ (2 * w3) + 8
  let inst := Circ.instantiate envD ae 800000 e c
  let run (d : Nat) : Nat × Nat :=
    let fwd := pyLoop3 w3 W3a W3b i d
    let seed :=
      (List.range (W3a * w3)).foldl
        (fun acc b => if d.testBit b then acc + 2 ^ (dlogB + 3 * b + 1) else acc) 0
      + (List.range (ell + 1)).foldl
        (fun acc b => if fwd.testBit b then acc + 2 ^ (resB + 3 * b + 1) else acc) 0
    let o := Circ.runOn e ae nq seed inst
    let rd (base : Nat) : Nat :=
      (List.range (ell + 1)).foldl
        (fun acc k => if o.getD (base + 3 * k + 1) false then acc + 2 ^ k else acc) 0
    (rd resB, rd helpB)
  let sample := [0, 1, 3, 5, 8]
  let bad := sample.filterMap fun d =>
    let got := run d
    let want := pyUnloop3 w3 W3a W3b i d (pyLoop3 w3 W3a W3b i d)
    -- ⚠ py measures `Q_unresult` out at the end, so what the CIRCUIT leaves there is what the
    -- model predicts BEFORE that release; the helper must be 0 in both.
    if got.2 == 0 && got.2 == want.2 then none else some (d, got, want)
  rep s!"circuit gUnloop3 leaves the helper at 0 (FORCED by mzDescending — see the note above), matching pyUnloop3, on {sample.length} exponents; failures {bad.take 3}"
    bad.isEmpty

-- ★★★★★ THE MASK IS EMITTED, AND IT IS TOFFOLI-FREE. py:24-27 allocates `Q_result` with
-- `scatter=True, scatter_range = 1 << mask_bits`, i.e. a uniform superposition over
-- `[0, 2^mask_bits)` — a Hadamard band on the accumulator's low value wires. It costs no Toffoli,
-- so no cost guard can see whether it is present; this one looks at the emitted gates.
#guard
  let g (k : String) : Nat := (smallD.find? (fun q => q.1 == k)).map (·.2) |>.getD 0
  let l := FormalRV.Shor.Program.GidneyWeld.flatC arrsD smallD (instD smallD gApproxModexp)
  let hs := l.filter fun x => match x with
    | FormalRV.Shor.Program.GidneyWeld.Instr.H w =>
        (List.range (g "maskBits")).any (fun b => w == g "accBase" + 3 * b + 1)
    | _ => false
  rep s!"the superposition mask is emitted: {hs.length} H on the accumulator's low {g "maskBits"} value wires"
    (hs.length == g "maskBits" && g "maskBits" > 0)

-- ★★★ ...and it lands on the ACCUMULATOR, not on the exponent. A mask on the wrong register
-- would still be Toffoli-free and still emit the right NUMBER of Hadamards.
#guard
  let g (k : String) : Nat := (smallD.find? (fun q => q.1 == k)).map (·.2) |>.getD 0
  let l := FormalRV.Shor.Program.GidneyWeld.flatC arrsD smallD (instD smallD gApproxModexp)
  -- ⚠ TWO-SIDED. `expBase` is no longer 0 (the gradient took wire 0), so the old one-sided
  -- `w < expBase + m` counted every Hadamard BELOW the exponent — including the X-basis
  -- releases and the gradient prep — and would have failed a correct circuit.
  let onExp := l.filter fun x => match x with
    | FormalRV.Shor.Program.GidneyWeld.Instr.H w => g "expBase" ≤ w && w < g "expBase" + g "m"
    | _ => false
  rep s!"no Hadamard touches Q_exponent [{g "expBase"}, +{g "m"}): {onExp.length}" onExp.isEmpty

/-! ### ★★★★★ THE KEYSTONE IS WELDED TO ITS PROVEN EGate

Everything above rests on `gidneyModAddRegMeas`. `FormalRV/Arithmetic/ModularAdder/
GidneyModAddReg.lean:41` defines that adder as an `EGate` with a PROVEN correctness theorem
(`gidneyModAddRegMeasured_correct`: `target := (x + b) % p`, ancillas released to 0), and its wire
layout IS this file's (`read_idx i = 3i`, `target_idx i = 3i+1`, `adder_n_qubits n = 3n+2`,
RippleCarryAdderDef.lean:40/43/49). So the transcription can be checked GATE FOR GATE.

★ Stated in two parts because the shipped gadget uses the CARRY-DISCARDING adder by design:
the carry-keeping mirror is gate-identical to the EGate, and the shipped one differs from that
mirror by exactly the dropped carry gates. Ported from the retired module so retiring it is not a
regression — this is the only place the transcription touches a proven object. -/

#guard
  let ok (bits p : Nat) : Bool × Nat × Nat :=
    let e : VarEnv := [("bits", bits), ("p", p), ("cb", 0)]
    let ours := FormalRV.Shor.Program.GidneyWeld.flatC baseArrs e
      (Circ.instantiate envD baseArrs 200000 e
        (gc "gidneyModAddRegMeasKeep" [v "bits", v "p", v "cb"]))
    let repo := FormalRV.Shor.Program.GidneyWeld.flatE
      (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured bits p)
    (ours == repo, ours.length, repo.length)
  let cases := [(3, 5), (4, 7), (5, 7), (5, 11), (6, 13), (8, 17)]
  rep s!"KEYSTONE WELD vs GidneyModAddReg.gidneyModAddRegMeasured: {cases.map (fun c => (c, ok c.1 c.2))}"
    (cases.all (fun c => (ok c.1 c.2).1 && (ok c.1 c.2).2.1 > 0))

-- ★★★★ ...and the SHIPPED gadget differs from that welded baseline by exactly 2 Toffoli — one
-- `gidneyLast` + `gidneyMeasLastRev` per addition, the carry a mod-`2^n` add discards.
#guard
  let d (bits p : Nat) : Nat × Nat :=
    let e : VarEnv := [("bits", bits), ("p", p), ("cb", 0)]
    let cost (g : String) : Nat :=
      ((Circ.instantiate envD baseArrs 200000 e (gc g [v "bits", v "p", v "cb"])).cost e baseArrs).toff
    (cost "gidneyModAddRegMeasKeep", cost "gidneyModAddRegMeas")
  let cases := [(3, 5), (4, 7), (5, 7), (6, 13), (8, 17)]
  rep s!"shipped vs welded baseline (keep, nocarry): {cases.map (fun c => (c, d c.1 c.2))}"
    (cases.all (fun c => (d c.1 c.2).1 == (d c.1 c.2).2 + 2))

-- ★★★★★ THE `|P| + 1` loop1 CALLS TELESCOPE TO ZERO. py:84-91 makes the extra call and then
-- asserts `Q_dlog.del_by_equal_to(0)`; if the sum did not vanish, that Z-basis measure-and-reset
-- would COLLAPSE THE EXPONENT SUPERPOSITION and the algorithm would produce nothing.
-- ⚠ NO EARLIER GUARD SAW THIS: the loop1 circuit-vs-model guard fixes `i := 0`, and the table
-- round-trip compares the decoder against `lookup1` itself. The defect lived at `i = |P|` only.
#guard
  let D := 20; let w1 := 3; let W1 := 4; let mx := 6
  let bad := ([2, 3, 6, 7] : List Nat).flatMap fun nP =>
    ([0, 1, 5, 37, 1234, 4095] : List Nat).filterMap fun y =>
      -- the driver runs loop1 at i = 0 … nP inclusive, accumulating into one register
      let fin := (List.range (nP + 1)).foldl (fun x i => pyLoop1 nP mx D w1 W1 i x y) 0
      if fin == 0 then none else some (nP, y, fin)
  rep s!"the |P|+1 loop1 calls telescope to 0, at 4 prime counts × 6 exponents; failures {bad.take 3}"
    bad.isEmpty

-- ★★★ NEG CONTROL: the retired `i % dTable.length` wrap does NOT telescope. Recorded with the
-- numbers so the regression cannot come back silently.
#guard
  let D := 20; let w1 := 3; let W1 := 4; let nP := 2
  let wrapAt (i k : Nat) : Nat := (dTable.getD (i % dTable.length) []).getD k 0
  let wrapped (y : Nat) : Nat :=
    (List.range (nP + 1)).foldl
      (fun x i =>
        (List.range W1).foldl
          (fun acc j =>
            let a := (y / 2 ^ (j * w1)) % 2 ^ w1
            (List.range w1).foldl
              (fun t b =>
                if a.testBit b then
                  let k := j * w1 + b
                  (t + (wrapAt i k + 2 ^ D - (if i == 0 then 0 else wrapAt (i-1) k) % 2 ^ D)) % 2 ^ D
                else t) acc) x) 0
  let nonzero := ([1, 5, 37, 1234] : List Nat).filter fun y => wrapped y != 0
  rep s!"NEG: the wrapping index leaves Q_dlog nonzero for {nonzero.length}/4 exponents, e.g. {(nonzero.take 2).map (fun y => (y, wrapped y))}"
    (nonzero.length > 0)

-- ★★★★★ EVERY OFFSET EACH LOOP EMITS STAYS INSIDE ITS OWN BAND — a NEW obligation class.
-- The value guards (`circuit == model`) CANNOT see a mis-addressed lookup whose result is only
-- PHASED: `gidneyCompare` never writes its target, so unloop3's comparison read the NEXT step's
-- cube — and at the last step `lookup4[i,0]` — while every semantic guard passed.
-- ★ THE RULE: a lookup whose result is only phased still has to read the RIGHT ROW. Check the
-- EMITTED OFFSET RANGE against the band, parametrically.
-- ⚠ W3a is ODD here (7, matching `rsaD`) as well as even: a globally sign-flipped table family
-- passes at even round counts. Six earlier defects hid behind parameters too small to reach them;
-- this one hides behind PARITY.
#guard
  let grid : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
    [ (6, 3, 5, 214, 7, 7, 5)      -- rsaD: W3a = 7, ODD
    , (2, 2, 2, 4, 4, 4, 3)        -- smallD: W3a = 4, even
    , (3, 2, 3, 8, 5, 5, 4)        -- ODD
    , (4, 3, 4, 16, 6, 6, 4)       -- even
    , (5, 3, 5, 32, 9, 7, 5) ]     -- ODD, and W3a ≠ W3b
  let bad := grid.filterMap fun q =>
    let (w1, w3, w4, W1, W3a, W3b, W4) := q
    let C := cube (2 * w3)
    -- loop3 emits cube 0 (startup) then `1 + j·W3b + k` for j ∈ [2,W3a), k ∈ [0,W3b)
    let l3Max := 1 + (W3a - 1) * W3b + (W3b - 1)
    -- unloop3 emits TWO cubes per step, steps `j·2·W3b + pass·W3b + k`
    let u3Max := 2 * ((W3a - 1) * 2 * W3b + W3b + (W3b - 1)) + 1
    let okL3 := (l3Max + 1) * C ≤ nL3a W3a W3b * C + nL3c * C
    let okU3 := (u3Max + 1) * C ≤ nL3b W3a W3b * C
    -- and neither may reach the next band
    let okSep := offL3a w1 w3 W1 + nL3a W3a W3b * C ≤ offL3b w1 w3 W1 W3a W3b
                 && offL3b w1 w3 W1 W3a W3b + nL3b W3a W3b * C ≤ offL4 w1 w3 w4 W1 W3a W3b
    if okL3 && okU3 && okSep then none
    else some (W3a, W3b, l3Max, u3Max, nL3b W3a W3b, okSep)
  rep s!"emitted offsets stay inside their own bands at {grid.length} settings (3 with ODD W3a); failures {bad}"
    bad.isEmpty

-- ★★★ NEG CONTROL, with the retired numbers: at `nL3b = 2·W3a·W3b` unloop3's last comparison
-- read landed exactly on `offL4`.
#guard
  let w1 := 6; let w3 := 3; let w4 := 5; let W1 := 214; let W3a := 7; let W3b := 7
  let C := cube (2 * w3)
  let oldSpan := 2 * W3a * W3b                      -- the retired size, in cubes
  let lastRead := (W3a - 1) * 2 * W3b + W3b + (W3b - 1) + 1   -- one past the last step's cube
  rep s!"NEG: retired band held {oldSpan} cubes; the last comparison read cube {lastRead} — {if lastRead ≥ oldSpan then "PAST THE END" else "inside"}"
    (lastRead ≥ oldSpan)

/-! ## §3b. FULL SHOR, FROM THE ALL-ZERO STATE

`gApproxModexp` is py's `approx_modexp` — the modular exponentiation. Shor's algorithm is that
PLUS the input superposition and the frequency-basis readout, neither of which the shipped python
contains (its `Q_exponent` arrives as a parameter already in superposition, and it `return`s
`Q_result` without measuring).

Starting from `|0…0⟩` the missing pieces are:
  1. `H` on every exponent wire — Ekerå–Håstad's TWO registers, `mx` and `my`
     (main.tex:827-833: `x` is `n/2 + ⌈n/(2s)⌉`, `y` is `⌈n/(2s)⌉`).
  2. the modexp, which internally masks `Q_result` (py:24-27's `scatter=True`).
  3. measure the accumulator — the CFS trick: measuring `f̃(x) + s` needs no uncompute
     (main.tex:458).
  4. the merged frequency-basis measurement on each exponent register, over a shared gradient. -/

def gShor : Circ :=
    -- 1. the input superposition — this is what makes the start state `|0…0⟩`
    forRange "b" n0 (v "m") (H (add (v "expBase") (v "b")))
    -- 2. the modular exponentiation (masks `Q_result` itself)
  ⨾ gApproxModexp
    -- 3. measure the accumulator (main.tex:461-462)
  ⨾ gc "mzDescending" [add (v "f") n1, add (v "accBase") n1, n3, v "cb"]
    -- 4. the readout, both registers, over ONE shared gradient
  ⨾ gc "gGradientPrep" [v "gradBits", v "gradBase"]
  ⨾ gc "gQftMeasure" [v "expBase", v "mx", v "gradBase", v "gradBits", v "cb"]
  ⨾ gc "gQftMeasure" [add (v "expBase") (v "mx"), v "my", v "gradBase", v "gradBits", v "cb"]

-- A phase-gate census over a fully instantiated (ground) circuit.
private def loopFree : Circ → Bool
  | .seq a b => loopFree a && loopFree b
  | .ite _ t e => loopFree t && loopFree e
  | .cif _ b | .ctrl _ b => loopFree b
  | .forRange _ _ _ _ | .forRangeH _ _ _ _ | .forRangeDown _ _ _ => false
  | .call _ _ _ => false
  | _ => true

-- ⚠★★★★★★ REPAIRED 2026-08-03.  This traversal had NO `.embed` arm and NO loop arms, so it fell
-- through to `| _ => 0` and DROPPED THE ENTIRE SUBTREE under an embed or a `forRange`.  Measured on
-- the per-prime program expanded at fuel 7: it reported 0 where the complete count is 25.
-- ⚠ The consumers below feed it `Circ.instantiate … 200000` output, which unrolls every loop, so the
-- guards were NOT wrong — the defect was latent.  It is repaired anyway: a traversal that can drop a
-- subtree is a trap for the next caller.
-- ★ The forced-total replacement is `SignedCircFold.foldAll`; new traversals must use it rather than
-- hand-writing a recursion (`foldAll_is_total`).
private def rzCount : Circ → Nat
  | .Rz _ _ => 1
  | .seq a b => rzCount a + rzCount b
  | .ite _ t e => rzCount t + rzCount e
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => rzCount b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => rzCount b
  | _ => 0

/-- `(wire, angle index)` for every `Rz`. ⚠ `rzSites` DISCARDS the index, so a guard built on it
    cannot see a wrong ANGLE — which is exactly how a reversed, `g`-independent phase-gradient
    ladder passed the gradient guard. Any claim about angles must use this. -/
private def rzAngles (env : VarEnv) (ae : ArrEnv) : Circ → List (Nat × Nat)
  | .Rz q k => [(q.eval env ae, k.eval env ae)]
  | .seq a b => rzAngles env ae a ++ rzAngles env ae b
  | .ite _ t e => rzAngles env ae t ++ rzAngles env ae e
  | .cif _ b | .ctrl _ b | .inv b => rzAngles env ae b
  -- ⚠ REPAIRED 2026-08-03 (see `rzCount`): the loop arms were missing entirely.
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => rzAngles env ae b
  -- ⚠ `.embed o` SHIFTS the wire but not the angle index.
  | .embed o b => (rzAngles env ae b).map (fun p => (p.1 + o.eval env ae, p.2))
  | _ => []

/-- The classical slots a circuit WRITES, with `runAt`'s convention: `embed` shifts qubit indices
    but NOT slots (GateLang.lean:883-885), so this deliberately does not shift them either. -/
private def measSlots (env : VarEnv) (ae : ArrEnv) : Circ → List Nat
  | .measure _ c => [c.eval env ae]
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => measSlots env ae b
  | .ite _ a b | .seq a b => measSlots env ae a ++ measSlots env ae b
  -- ⚠ REPAIRED 2026-08-03: the loop arms were missing, so slots written inside a `forRange` were
  -- invisible.  The `.embed` arm was already present and deliberately does NOT shift (see docstring).
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measSlots env ae b
  | _ => []

/-- Targets of `Rz`, with the classical slot controlling each (`none` when uncontrolled). -/
private def rzSites (env : VarEnv) (ae : ArrEnv) : Circ → List (Option Nat × Nat)
  | .Rz q _ => [(none, q.eval env ae)]
  | .seq a b => rzSites env ae a ++ rzSites env ae b
  | .ite _ t e => rzSites env ae t ++ rzSites env ae e
  | .ctrl _ b | .inv b => rzSites env ae b
  | .cif c b => (rzSites env ae b).map (fun p => (some (c.eval env ae), p.2))
  -- ⚠ REPAIRED 2026-08-03 (see `rzCount`): the loop arms were missing entirely.
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => rzSites env ae b
  -- ⚠ `.embed o` SHIFTS the qubit index, so the reported TARGET must be shifted too — otherwise the
  -- guard compares wires from different frames.  The classical slot follows `runAt`'s convention and
  -- is NOT shifted (see `measSlots` below, `GateLang.lean:883-885`).
  | .embed o b => (rzSites env ae b).map (fun p => (p.1, p.2 + o.eval env ae))
  | _ => []

-- ★★★★★ FULL SHOR IS WELL-FORMED FROM |0…0⟩: every call resolves with matching arity, the whole
-- program instantiates call-free, and its cost is defined.
#guard
  let c := instD smallD gShor
  rep s!"gShor: call-free = {Circ.noCall c}, cost-defined = {c.costDefined smallD arrsD}, instrs = {(FormalRV.Shor.Program.GidneyWeld.flatC arrsD smallD c).length}"
    (Circ.noCall c && c.costDefined smallD arrsD)

-- ★★★★ IT IS SHOR, NOT JUST THE MODEXP. The readout adds measurements and Toffoli (each merged
-- rotation is a constant ADDITION into the gradient), and the ONLY rotations in the whole program
-- come from preparing the gradient ONCE per shot — the per-stage kickback emits none.
-- ⚠ THE RETIRED VERSION OF THIS GUARD ASSERTED `rot == 0` FOR THE WHOLE PROGRAM. That held only
-- because `gGradientPrep` was a stub whose loop variable was unused; a real gradient carries one
-- angle per wire. The invariant that actually distinguishes merged-kickback from a rotation
-- ladder is that `gQftMeasure` ITSELF is rotation-free, which is what this now checks.
#guard
  let vecOf (c : Circ) : Nat × Nat × Nat :=
    let k := (instD smallD c).cost smallD arrsD
    (k.toff, k.rot, k.meas)
  let full := vecOf gShor
  let mex := vecOf gApproxModexp
  let prep := vecOf (gc "gGradientPrep" [v "gradBits", v "gradBase"])
  let read := vecOf (gc "gQftMeasure" [v "expBase", v "mx", v "gradBase", v "gradBits", v "cb"])
  rep s!"gShor {full}; modexp {mex}; prep {prep}; one readout {read}"
    ( full.2.2 > mex.2.2 && full.1 > mex.1
      && mex.2.1 == 0                -- the modexp is rotation-free
      && read.2.1 == 0               -- ★ and so is the readout: every angle is KICKBACK
      && full.2.1 == prep.2.1 )      -- so all rotations are the one-time gradient prep

-- ★★★★★ THE READOUT IS LINEAR, NOT QUADRATIC — main.tex:1598's `n-1` merged adaptive phase
-- gates. Each is one controlled constant-addition into the gradient, costing `gradBits - 1`.
-- ⚠ A textbook Griffiths-Niu ladder would be `w(w-1)/2`; at `w = 6` that is 15 rather than 5.
#guard
  let adds (w : Nat) : Nat :=
    let e : VarEnv := [("base", 0), ("w", w), ("gradBase", 400), ("gradBits", 24), ("cb", 0)]
    (((Circ.instantiate envD arrsD 400000 e
        (gc "gQftMeasure" [v "base", v "w", v "gradBase", v "gradBits", v "cb"])).cost e arrsD).toff)
      / 23
  rep s!"readout is LINEAR in w: {(List.range 7).map (fun i => (i+1, adds (i+1)))}"
    ((List.range 7).all fun i => adds (i + 1) == i)

-- ★★★ THE GRADIENT IS PREPARED ONCE, is Toffoli-free, and carries ONE ANGLE PER WIRE.
-- ⚠ THE RETIRED GUARD ASSERTED `t == 159` (the paper's gridsynth figure, main.tex:1659-1661).
-- That was CIRCULAR: the stub body was literally `forRange i < 159 (Rz gradBase 2)`, so the
-- guard checked the encoding against itself and could not fail. Worse, it certified an object
-- with NO gradient structure at all — every rotation on one wire.
-- ★ 159 T is a GRIDSYNTH SYNTHESIS cost for approximating these angles to a target precision.
-- This cost model does not do synthesis, so that number is NOT derivable here and this file must
-- not claim it. What IS checkable is the structure: `g` wires, each with `H` and its own angle.
#guard
  let g := 24
  let e : VarEnv := [("gradBits", g), ("gradBase", 400)]
  let c := Circ.instantiate envD arrsD 200000 e (gc "gGradientPrep" [v "gradBits", v "gradBase"])
  let k := c.cost e arrsD
  let sites := (rzSites e arrsD c).map (fun p => p.2)
  -- ★★★★★ THE ANGLES, NOT JUST THE WIRES. `rzSites` DISCARDS the `Rz` index, so the version of
  -- this guard that used it could not see a wrong angle — and did not: the ladder was `i+1`,
  -- reversed and independent of `g`. main.tex:1604 wants bit weight `2^i` phased by `2^{i-g}`
  -- turns, and `Circ.Rz q k` is `1/2^{k+1}` turns, so the index must be `g-i-1`.
  let angles := rzAngles e arrsD c
  let hWires := (List.range g).map (fun i => 400 + 3 * i + 1)
  let gotH := (FormalRV.Shor.Program.GidneyWeld.flatC arrsD e c).filterMap (fun x =>
    match x with | .H q => some q | _ => none)
  rep s!"gGradientPrep: toff = {k.toff}, rot = {k.rot}, (wire, angle index) = {angles}"
    ( k.toff == 0
      && sites.length == g                      -- one angle per gradient wire …
      && sites.eraseDups.length == g             -- … and NOT all on the same wire (the stub's bug)
      -- ★ ON THE ADDER'S TARGET WIRES `+3i+1`, not the addend wires `+3i`. The retired body
      -- prepared the gradient on the very wires the constant load overwrites, so the kickback
      -- added a constant into |0…0⟩ and phased nothing.
      && sites == hWires
      -- ★ and the DESCENDING ladder that makes it a gradient: wire `3i+1` carries index `g-i-1`
      && angles == (List.range g).map (fun i => (400 + 3 * i + 1, g - i - 1))
      -- ★ and an `H` on every gradient wire (the `|+⟩` the ladder phases), which the retired
      -- guard also never looked at despite its docstring naming it
      && gotH == hWires )

-- ★★★★ NO QUBIT RECYCLING — main.tex:152: "their method is incompatible with 'qubit recycling',
-- reviving an old bottleneck on the number of INPUT qubits." So BOTH exponent registers stay live
-- for the whole shot: `m = mx + my` wires, each measured exactly once by the readout.
#guard
  let g (k : String) : Nat := (smallD.find? (fun q => q.1 == k)).map (·.2) |>.getD 0
  rep s!"exponent is mx + my = {g "mx"} + {g "my"} = {g "m"} wires, none recycled"
    (g "mx" + g "my" == g "m" && g "mx" > 0 && g "my" > 0)

/-! ### ★★★★★ Reference model: `approx_modexp` ITSELF — the driver, not just its parts

Every model above covers ONE python function. This one composes them exactly as `gOnePrime` and
`gApproxModexp` compose the circuits, so the end-to-end guard finally has an oracle for the
register the algorithm actually returns.

```python
Q_dlog = 0 ; Q_result = 0
for i in range(len(conf.periods)):
    loop1(Q_dlog, Q_exponent, vent, i, conf)
    Q_compressed = loop2(Q_dlog, p-1, p.bit_length())
    Q_residue    = loop3(Q_compressed, i, conf, qpu)
    loop4(Q_residue, Q_result, i, conf, qpu)
    unloop3(Q_residue, Q_compressed, i, conf, qpu)   # → Q_residue back to |0…0⟩
    unloop2(Q_dlog, p-1, p.bit_length())
loop1(Q_dlog, Q_exponent, vent, i = len(conf.periods), conf)
return Q_result
```
★ `unloop3` contributes NOTHING to the returned value: it drives the helper to 0 and measures
`Q_unresult` out (py:324-325), so the next prime's `loop3` starts from a cleared register. That is
why the model can omit it here — and `pyUnloop3 ∘ pyLoop3` is separately pinned above, so the
omission is a THEOREM of the models rather than an assumption of this one.
★ `Q_compressed` is `Q_target[:n]`, the low `cl` bits (py:153). -/
def pyApproxModexp (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) : Nat × Nat :=
  let st := (List.range nP).foldl
    (fun (st : Nat × Nat) i =>
      let dlog1 := pyLoop1 nP mx D w1 W1 i st.1 y
      let comp  := pyLoop2 D cl (pAt i - 1) dlog1
      let res   := pyLoop3 w3 W3a W3b i (comp % 2 ^ cl)
      let acc   := pyLoop4 w4 W4 trunc i st.2 res
      (pyUnloop2 D cl (pAt i - 1) comp, acc)) (0, 0)
  (pyLoop1 nP mx D w1 W1 nP st.1 y, st.2)

-- ★★★★★ END TO END, FROM THE ALL-ZERO STATE, READING THE REGISTER py RETURNS.
--
-- ⚠⚠ THE OLD FORM OF THIS GUARD WAS VACUOUS, AND SAYING SO IS THE POINT. It read `Q_dlog` and
-- `Q_helper` — both of which `mzDescending` forces to 0 UNCONDITIONALLY at the end of the
-- program. A circuit that did no table arithmetic at all passed it. Those two reads are KEPT
-- (they are py:91 / py:207's own assertions and are worth stating) but they are no longer the
-- evidence: `Q_result`, the value `approx_modexp` RETURNS, is read against `pyApproxModexp`, and
-- nothing forces THAT register to anything.
--
-- ⚠ Run at the SMALLEST honest setting — the 17-bit loop3 registers make this expensive — with
-- the exponent seeded to a concrete value rather than a superposition, since `runOn` is a
-- BIT-VALUE semantics. That tests the arithmetic path, not the interference. The `scatter` mask
-- (py:24-27) is a band of `H`, which `runOn` reads as the identity, so the model starts `Q_result`
-- at 0 and the guard is about the ACCUMULATION, not the mask (which §6 checks structurally).
#guard
  let g (k : String) : Nat := (smallD.find? (fun q => q.1 == k)).map (·.2) |>.getD 0
  let c := instD smallD gApproxModexp
  let nq := g "top" + 8
  let run (y : Nat) : Nat × Nat × Nat :=
    let seed := (List.range (g "m")).foldl
      (fun acc b => if y.testBit b then acc + 2 ^ (g "expBase" + b) else acc) 0
    let o := Circ.runOn smallD arrsD nq seed c
    let rd (base bits : Nat) : Nat :=
      (List.range bits).foldl
        (fun acc k => if o.getD (base + 3 * k + 1) false then acc + 2 ^ k else acc) 0
    (rd (g "dlogBase") (g "D"), rd (g "helpBase") (g "ell" + 1), rd (g "accBase") (g "f" + 1))
  let want (y : Nat) : Nat :=
    (pyApproxModexp (g "P") (g "mx") (g "D") (g "cl") (g "w1") (g "W1") (g "w3") (g "W3a")
       (g "W3b") (g "w4") (g "W4") (g "trunc") y).2
  -- ★★★ THE SAMPLE STRADDLES `mx = 9` DELIBERATELY. `520` and `3000` set exponent bits 9 and
  -- 11, which belong to Ekerå–Håstad's `y` register and must be exponentiated over
  -- `h = g^(N-1)`. Without them the CIRCUIT never reads a single `D^h` row and G2 would be
  -- tested only at the model level — which is exactly how a single-base program passed every
  -- guard in this file for months: they all used small exponents.
  let sample := [0, 1, 5, 520, 3000]
  let bad := sample.filterMap fun y =>
    let st := run y
    if st.1 == 0 && st.2.1 == 0 && st.2.2 == want y then none else some (y, st, want y)
  rep s!"END TO END: Q_result == pyApproxModexp, and Q_dlog = Q_helper = 0 (py:91/207), on {sample.length} exponents; failures {bad}"
    bad.isEmpty

-- ★★★ ...AND THE Q_result READ IS NOT VACUOUS: the model is NON-CONSTANT in the exponent, so a
-- circuit that ignored `Q_exponent` — or accumulated nothing — could not pass the guard above.
-- ⚠ THIS IS THE CLAUSE THE OLD GUARD LACKED. `Q_dlog = 0` and `Q_helper = 0` are forced by
-- `mzDescending` whatever the program computes; "matches a constant" would have been just as
-- weak. Both anti-vacuity directions are asserted: the model varies, and the value is nonzero.
#guard
  let g (k : String) : Nat := (smallD.find? (fun q => q.1 == k)).map (·.2) |>.getD 0
  let want (y : Nat) : Nat :=
    (pyApproxModexp (g "P") (g "mx") (g "D") (g "cl") (g "w1") (g "W1") (g "w3") (g "W3a")
       (g "W3b") (g "w4") (g "W4") (g "trunc") y).2
  let vals := ([0, 1, 5, 7, 13] : List Nat).map want
  rep s!"ANTI-VACUITY: pyApproxModexp's Q_result over 5 exponents = {vals}"
    (vals.eraseDups.length ≥ 4 && vals.all (fun x => x != 0))

-- ★★★★★ ...AND THE EKERÅ–HÅSTAD SECOND BASE IS LOAD-BEARING IN IT. `mx = 9` at `smallD`, so
-- exponent bits 9-11 are `y` bits and must be exponentiated over `h = g^(N-1)`, not `g`. A
-- single-base program (the state of this file before) agrees on every `y < 2^mx` and DIVERGES
-- above it — which is exactly why no previous guard could see the gap: they all used small
-- exponents. The sweep below straddles `mx` deliberately.
#guard
  let g (k : String) : Nat := (smallD.find? (fun q => q.1 == k)).map (·.2) |>.getD 0
  let mx := g "mx"
  let two (y : Nat) : Nat :=
    (pyApproxModexp (g "P") mx (g "D") (g "cl") (g "w1") (g "W1") (g "w3") (g "W3a")
       (g "W3b") (g "w4") (g "W4") (g "trunc") y).2
  -- `mx := m` is the degenerate single-base program: every bit read off the `g` table.
  let one (y : Nat) : Nat :=
    (pyApproxModexp (g "P") (g "m") (g "D") (g "cl") (g "w1") (g "W1") (g "w3") (g "W3a")
       (g "W3b") (g "w4") (g "W4") (g "trunc") y).2
  let below := ([0, 1, 5, 13, 255] : List Nat)          -- pure `x`: the two must AGREE
  let above := ([512, 1024, 2748, 4095] : List Nat)     -- touches `y`: they must DIFFER
  let agreeLo := below.filter (fun y => one y == two y)
  let differHi := above.filter (fun y => one y != two y)
  rep s!"EH: one-base ≡ two-base for y < 2^{mx} ({agreeLo.length}/{below.length}), and DIFFERS above ({differHi.length}/{above.length})"
    (agreeLo.length == below.length && differHi.length == above.length)

-- ★★★★ AND THE PAPER'S OWN REGISTER SIZES COME OUT OF `mxOf`/`myOf`. main.tex:832-833 gives
-- `|x| = n/2 + ⌈n/(2s)⌉` and `|y| = ⌈n/(2s)⌉`; main.tex:1166 fixes `s = 8, m = 1280` at n = 2048.
-- ⚠ The retired split was `(m - m/2, m/2)` = 640/640, which matches the paper at NO parameter.
-- ⚠⚠ AND THE CLOSED FORM IS CONDITIONAL — see `myOf`'s docstring. It equals `⌈n/(2s)⌉` exactly
-- when `s ∣ n/2`. The last row below sits OUTSIDE that regime and is asserted to FAIL, so the
-- precondition is DEMONSTRATED here rather than left as a remark: three passing in-regime rows
-- would otherwise read as an unconditional identity, which is precisely the kind of claim this
-- file has shipped before and had to retract.
#guard
  -- (n, m, s, expected |x|, is the closed form expected to hold?)
  let rows : List (Nat × Nat × Nat × Nat × Bool) :=
    [ (2048, 1280, 8, 1152, true)     -- the paper's own row: |x| = 1152, |y| = 128
    , (1024,  640, 8,  576, true)
    , (3072, 1920, 8, 1728, true)
    , (2050, 1283, 8, 1154, false) ]  -- n/2 = 1025, 8 ∤ 1025 ⇒ OUT of regime:
                                      -- ⌈1025/8⌉ = 129 but 1283/10 = 128, so |x| comes out
                                      -- 1155 where the paper's formula wants 1154.
  let bad := rows.filterMap fun q =>
    let (n, m, s, wantMx, inRegime) := q
    let holds := mxOf m s == wantMx && myOf m s == m - wantMx
    -- `mxOf + myOf = m` is unconditional; agreement with ⌈n/(2s)⌉ is not
    if holds == inRegime && mxOf m s + myOf m s == m && (((n / 2) % s == 0) == inRegime) then none
    else some (n, m, s, mxOf m s, myOf m s, wantMx, inRegime, holds)
  rep s!"EH register split: {rows.map (fun q => (q.1, mxOf q.2.1 q.2.2.1, myOf q.2.1 q.2.2.1, q.2.2.2.2))}; failures {bad}"
    ( bad.isEmpty && mxOf 1280 8 == 1152 && myOf 1280 8 == 128
      -- the out-of-regime row really does disagree, so the precondition is load-bearing
      && mxOf 1283 8 == 1155 && myOf 1283 8 == 128 )

-- ★★★ `h = g^(N-1) mod N` IS THE PAPER'S SECOND BASE, AND ITS TABLE IS GENUINELY DIFFERENT.
-- main.tex:838-841 derives `d = dlog_g(h) = p+q-2` for `N = pq`; this instance's `N` really does
-- factor into two similarly-sized primes, so the derivation applies rather than being assumed.
-- ⚠ ANTI-VACUITY: if `dTableH` happened to equal `dTable`, the whole two-base structure would be
-- a no-op that every guard above would still pass.
#guard
  let rows := (List.range FormalRV.Shor.Program.Gidney2025Residue.P.length).map fun i =>
    (i, (dTable.getD i []).take 3, (dTableH.getD i []).take 3)
  let same := (List.range FormalRV.Shor.Program.Gidney2025Residue.P.length).filter fun i =>
    dTable.getD i [] == dTableH.getD i []
  rep s!"h = g^(N-1) mod N = {hBase}; D^g vs D^h heads {rows}; identical rows {same.length}"
    ( hBase != gBase && same.isEmpty
      && (List.range FormalRV.Shor.Program.Gidney2025Residue.P.length).all
           (fun i => (dTableH.getD i []).length == dTableBits) )

/-! ## §6. THE PHASE LAYER

★★★★★ WHY THIS SECTION EXISTS, AND WHY IT IS NOT MORE `runOn` GUARDS.

`Circ.runOn` is a BIT-VALUE semantics. A phase gate moves NO BITS, so `runOn` cannot distinguish
the vent from `skip` — which is precisely how `ventCorrectAt` sat in this file as an EXACT
IDENTITY while 53 guards, six verified reference models, and a clean end-to-end modexp run all
passed. The cost guards could see it (they count gates) but only ever looked at Toffolis, and
every phase correction here is Toffoli-free.

★ THE PROOF OBLIGATION THAT WOULD HAVE CAUGHT IT: for each gadget whose contribution is purely
a phase, assert something about the EMITTED GATES — how many, on which wires, under which
classical controls — and give each load-bearing parameter a NEGATIVE CONTROL showing the circuit
CHANGES when it changes. Value-level agreement with a reference model is not evidence about
phases and must never be reported as if it were. -/

/-! ### P1. The vent is a BITWISE CZ against loop3's measured mask — not an identity -/

-- ★★★★★ py:297-298 `qpu.cz(Q_helper, phase_mask)`, WITH AN ORACLE TAKEN FROM `gLoop3` ITSELF.
--
-- ⚠⚠⚠ THE PREVIOUS VERSION OF THIS GUARD COULD NOT FAIL, AND DID NOT. It built its `want` from
-- the vent call's OWN arguments (`helpBase`, stride 3) and justified itself by citing a
-- `mzDescending [ell+1, helpBase, 3]` in `gLoop3` — a call that measures the ADDEND band, not the
-- register. py:207's `push_uncompute_info(Q_helper.mx_rz())` releases `Q_helper`, whose qubits are
-- the VALUE band `helpBase+3b+1`. So the vent was controlled by slots nothing writes and phased
-- wires that are |0…0⟩: an EXACT IDENTITY, certified by a guard that restated its own input.
--
-- ★ THE ORACLE NOW: run `gLoop3`, collect the classical slots IT ACTUALLY WRITES on the helper,
-- and require the vent's controls to be exactly that set — and its `Z` targets to be the same
-- wires. Nothing in this guard mentions the vent's arguments, so a re-introduced off-by-one fails.
#guard
  let w3 := 2; let W3a := 4; let W3b := 2; let ell := 5; let i := 0
  let dlogB := 0; let resB := 60; let helpB := 120; let addrB := 180; let ppB := 200
  let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", pAt i),
                     ("dlogBase", dlogB), ("resBase", resB), ("addrBase", addrB),
                     ("ppBase", ppB), ("helpBase", helpB), ("cb", 0)]
  -- what loop3 measured on the helper, per py:207 — the ORACLE
  let l3 := Circ.instantiate envD arrsD 900000 e
    (gc "gLoop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase", v "resBase"
                 , v "addrBase", v "ppBase", v "helpBase", n0, v "recBase", v "cb" ])
  let helperSlots := ((measSlots e arrsD l3).filter
    (fun q => helpB ≤ q && q ≤ helpB + 3 * ell + 2)).eraseDups.mergeSort (· ≤ ·)
  -- what the vent emits, as `gUnloop3` calls it
  let u3 := Circ.instantiate envD arrsD 900000 e
    (gc "gUnloop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase", v "resBase"
                   , v "addrBase", v "ppBase", v "helpBase", n0, n0, n0, v "recBase", v "cb" ])
  -- ⚠⚠ THE HELPER NOW CARRIES **TWO** DISTINCT PHASE-PAYMENT MECHANISMS, and a guard that does
  -- not separate them reports one as a violation of the other:
  --   py:298 `qpu.cz(Q_helper, phase_mask)`  — pays the HELPER's own py:207 `mx_rz`.
  --          Controls AND targets are the helper VALUE band `helpB+3b+1`. That is `ventCorrectAt`.
  --   py:321 `qpu.z(phase_table[Q_l])`       — pays the LOOKUP's release. Controls are the
  --          helper ADDEND band `helpB+3b` (where the hoisted `mxDescending` puts the outcomes)
  --          and targets are the POWER-PRODUCT band. That is `ventPhaseup`.
  -- So this guard selects `ventCorrectAt` BY TARGET (phases landing on `Q_helper` itself) and
  -- checks those; §6d and the `ventPhaseup` census below cover the other.
  let wantBand := (List.range (ell + 1)).map (fun b => helpB + 3 * b + 1)
  let onHelperTgt := (rzSites e arrsD u3).filter (fun q => wantBand.contains q.2)
  let ventCtl := (onHelperTgt.filterMap (fun q => q.1)).eraseDups.mergeSort (· ≤ ·)
  let ventTgt := (onHelperTgt.map (fun q => q.2)).eraseDups.mergeSort (· ≤ ·)
  rep s!"P1: loop3 measured helper slots {helperSlots}; ventCorrectAt controls {ventCtl}, targets {ventTgt}"
    ( ventCtl == wantBand && ventTgt == wantBand
      && wantBand.all (fun q => helperSlots.contains q) )

-- ★ NEGATIVE CONTROL: the ADDEND band — the wires the old call used — carries NO vent phase, and
-- `gLoop3` writes no classical slot there either. If either became nonempty the fix has regressed.
#guard
  let w3 := 2; let W3a := 4; let W3b := 2; let ell := 5; let i := 0
  let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", pAt i),
                     ("dlogBase", 0), ("resBase", 60), ("addrBase", 180), ("ppBase", 200),
                     ("helpBase", 120), ("cb", 0)]
  let helpB := 120
  let u3 := Circ.instantiate envD arrsD 900000 e
    (gc "gUnloop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase", v "resBase"
                   , v "addrBase", v "ppBase", v "helpBase", n0, n0, n0, v "recBase", v "cb" ])
  let addendBand := (List.range (ell + 1)).map (fun b => helpB + 3 * b)
  let valBand := (List.range (ell + 1)).map (fun b => helpB + 3 * b + 1)
  -- ⚠ scoped to phases TARGETING `Q_helper` — `ventPhaseup` legitimately controls off the addend
  -- band (that is where the lookup's outcomes now live) but targets the power products, not here.
  let onAddend := (rzSites e arrsD u3).filter (fun q =>
    valBand.contains q.2 && (match q.1 with | some c => addendBand.contains c | none => false))
  -- ⚠ SCOPED TO PHASES THAT TARGET THE HELPER. `rzSites` reports a QUANTUM `ctrl` as
  -- `none` (it tracks only classical `cif` controls), so `phaseupPP`'s `CZ`s — which target the
  -- ADDRESS and power-product bands — read as "uncontrolled" and would swamp this count. The
  -- invariant that matters is about the vent's own phases, i.e. the ones landing on `Q_helper`.
  let orphanOnHelper := (rzSites e arrsD u3).filter (fun q =>
    q.1 == none && valBand.contains q.2)
  rep s!"P1 NEG: {onAddend.length} vent phases controlled off the ADDEND band (want 0), {orphanOnHelper.length} uncontrolled phases on Q_helper (want 0)"
    (onAddend.isEmpty && orphanOnHelper.isEmpty)

/-! ### P2/P3. The phaseup reads THIS module's bands, at each environment's own widths -/

-- ★ `Tbar` used to be `Gidney2025Phaseup.tbarBanded 2 2 2`, which re-bands its argument by
-- `idx % 4096` under the DELETED `Gidney2025Full`'s layout and is hard-wired to widths matching
-- NEITHER environment. Measured, an rsaD 6-bit phaseup emitted 4 CZs out of 64 — ≥75% of every
-- masked-phase pattern structurally absent. It is now `phaseAt`, flat over the same index space
-- as `Tanf`, so a band offset means the same thing to both readers.
-- The observable that separates the two: pattern DENSITY, and SENSITIVITY to the offset.
#guard
  let w3 := 3                                  -- rsaD's window
  let a := 2 * w3
  let e : VarEnv := [("addrBase", 0), ("ppLow", 64), ("ppHigh", 200), ("cb", 0)]
  let counts := (List.range 8).map fun t =>
    rzCount (Circ.instantiate envD baseArrs 400000 e
      (gc "phaseupPP" [lit a, v "addrBase", v "ppLow", v "ppHigh", lit (t * 2 ^ a)]))
  let total := counts.foldl (· + ·) 0
  let distinct := counts.foldl (fun acc c => if acc.contains c then acc else c :: acc) []
  rep s!"P2/P3 phaseup density over 8 bands = {counts} (2^{a} = {2 ^ a} slots)"
    -- every band nonempty, mean density above a quarter, and the offset is LOAD-BEARING
    (counts.all (fun c => c > 0) && 4 * total ≥ 8 * 2 ^ a / 4 && distinct.length ≥ 2)

/-! ### P5. `gUnloop3Step`'s vent slot is a real parameter, distinct from its table slot -/

-- ★ py:280 (pass 1) makes a FRESH vent on unloop3's own `lookup3b`; py:305-306 (pass 2) uses
-- `phase_table` POPPED off the stack — pushed by LOOP3 at py:202 — so it vents on loop3's
-- `lookup3a` cube instead. Before this fix both passes vented on unloop3's own band.
-- The obligation: `ventOff` must CHANGE THE CIRCUIT. If it does not, the caller's choice is
-- unobservable and the distinction above is not actually implemented.
#guard
  let w3 := 2; let ell := 16
  let e : VarEnv := [("w3", w3), ("ell", ell), ("p", 35597), ("dlogBase", 0), ("resBase", 60),
                     ("addrBase", 180), ("ppBase", 200), ("helpBase", 120), ("cb", 0)]
  let step (tOff ventOff : Nat) : Circ :=
    Circ.instantiate envD baseArrs 400000 e
      (gc "gUnloop3Step" [ v "w3", v "ell", v "p", v "dlogBase", v "resBase", v "addrBase"
                         , v "ppBase", v "helpBase", n2, n0, lit tOff, lit ventOff, v "recBase", add (v "recBase") n1, v "cb" ])
  -- ⚠ A SINGLE PAIR IS NOT A TEST. `ventOff = 4096` and `8192` happen to give identical
  -- patterns at `a = 4`, so the first version of this guard "failed" a correct circuit. The
  -- obligation is that `ventOff ↦ circuit` is NON-CONSTANT, which needs a sweep.
  let fp (c : Circ) : Nat :=
    (rzSites e baseArrs c).foldl (fun a p => (a * 31 + p.2 + 7) % 1000003) (rzCount c)
  let fps := (List.range 8).map fun t => fp (step 4096 (t * 2 ^ (2 * w3)))
  let distinct := fps.foldl (fun acc x => if acc.contains x then acc else x :: acc) []
  rep s!"P5 ventOff is load-bearing: {distinct.length} distinct patterns over 8 bands"
    (rzCount (step 4096 4096) > 0 && distinct.length ≥ 2)

-- ★ AND the two passes really do vent on different bands: pass 2's slot tracks `ventA`, not
-- `tOff`. Perturbing ONLY `ventA` must change `gUnloop3`, which was false before this fix.
#guard
  let w3 := 2; let W3a := 4; let W3b := 2; let ell := 8
  let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", 35597),
                     ("dlogBase", 0), ("resBase", 60), ("addrBase", 180), ("ppBase", 200),
                     ("helpBase", 120), ("cb", 0)]
  let run (ventA : Nat) : Circ :=
    Circ.instantiate envD baseArrs 900000 e
      (gc "gUnloop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase", v "resBase"
                     , v "addrBase", v "ppBase", v "helpBase", n0, n0, lit ventA, v "recBase", v "cb" ])
  let fp (c : Circ) : Nat :=
    (rzSites e baseArrs c).foldl (fun a p => (a * 31 + p.2 + 7) % 1000003) (rzCount c)
  let fps := (List.range 6).map fun t => fp (run (t * 2 ^ (2 * w3)))
  let distinct := fps.foldl (fun acc x => if acc.contains x then acc else x :: acc) []
  rep s!"P5 gUnloop3 depends on ventA: {distinct.length} distinct patterns over 6 bands"
    (distinct.length ≥ 2)

-- ★★★★★ Every vent in `gUnloop3` fires: one per round, `ell+1` phase gates each, and they are the
-- only classically-controlled phases on the helper band.
-- ⚠⚠⚠ THIS GUARD WAS PASSING WHILE THE VENT WAS AN EXACT IDENTITY, because it looked for controls
-- on `(s - helpB) % 3 == 0` — the stride-3 ADDEND band — which is where the broken call put them.
-- `Q_helper`'s qubits, and py:207's `mx_rz` outcomes, are the VALUE band `(s - helpB) % 3 == 1`.
-- So a census that counted the right NUMBER on the wrong BAND certified the defect. Both the band
-- and the count are pinned now, and the band is the one py's `Q_helper` actually occupies.
#guard
  let w3 := 2; let W3a := 4; let W3b := 8; let ell := 16; let helpB := 120
  let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", 35597),
                     ("dlogBase", 0), ("resBase", 60), ("addrBase", 180), ("ppBase", 200),
                     ("helpBase", helpB), ("cb", 0)]
  let inst := Circ.instantiate envD baseArrs 900000 e
    (gc "gUnloop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase", v "resBase"
                   , v "addrBase", v "ppBase", v "helpBase", n0, n0, n0, v "recBase", v "cb" ])
  -- ★ the VALUE band: control slot `helpB + 3b + 1`, target wire `helpB + 3b + 1`
  let onHelper := (rzSites e baseArrs inst).filter fun p =>
    match p.1 with
    | none => false
    | some s => s ≥ helpB + 1 && s ≤ helpB + 3 * ell + 1 && (s - helpB) % 3 == 1
  -- NEG: nothing may be controlled off the ADDEND band, which is where the identity defect sat
  -- ★ the LOOKUP vent (`ventPhaseup`, py:321) controls off the ADDEND band, where the hoisted
  -- `mxDescending` now leaves the lookup's X-basis outcomes. It must be NON-EMPTY: before the
  -- keystone was split those outcomes landed on slots `3k` and no vent could read them.
  let onAddend := (rzSites e baseArrs inst).filter fun p =>
    match p.1 with
    | none => false
    | some s => s ≥ helpB && s ≤ helpB + 3 * ell + 2 && (s - helpB) % 3 == 0
  rep s!"vents in gUnloop3: {onHelper.length} ventCorrectAt on the VALUE band (want {(W3a - 2) * (ell + 1)}), {onAddend.length} ventPhaseup off the ADDEND band (want > 0)"
    (onHelper.length == (W3a - 2) * (ell + 1) && !onAddend.isEmpty)

/-! ### P6. ⚠⚠⚠ THE py:316 PASS-2 GUARD IS **UNREPRESENTABLE AT THIS LAYOUT** — measured, not argued

py's two unloop3 passes carry DIFFERENT guards.  Verbatim, from
`Library/2505.15917/source/assets/gen/detailed_example_code.py`:

    py:288  not_phase_wrap = Q_helper[-1].mx_rz()        # pass 1
    py:290  if not_phase_wrap:
    ...
    py:305  phase_wrap, phase_table = qpu.pop_uncompute_info()      # pass 2
    py:314  not_phase_wrap = Q_helper[-1].mx_rz()
    py:316  if phase_wrap ^ not_phase_wrap:

where `phase_wrap` is the bit LOOP3 pushed at py:201-202:

    py:201  phase_wrap = Q_helper[-1].mx_rz()
    py:202  qpu.push_uncompute_info((phase_wrap, table.vent))

`gUnloop3` calls the SAME `gUnloop3Step` for both passes, whose single `Circ.cif` carries pass 1's
constant guard.  **The XOR is absent.**  A line-by-line diff of py:277-295 against py:302-321 shows
the two pass bodies are otherwise statement-for-statement identical: the table identity (py:280 vs
py:306) and the vent target (py:295 vs py:321) are already carried by the caller's `tOff`/`ventOff`,
per this gadget's own parameter docs.  So the guard is the ONLY unmodelled difference.

⚠⚠⚠ **AND IT CANNOT BE REPAIRED BY BRACKETING THE `cif`.**  `phase_wrap` is produced by
`gidneyModAddBack`'s closing `H ⨾ Circ.mz`, whose classical slot is `3(bits+1)+2` — and
`Circ.embed` shifts QUBIT indices but NOT classical slots (`GateLang.lean:883-885`), so at
`bits := ell` EVERY caller writes the SAME absolute slot `3(ell+1)+2`.  It is a per-step SCRATCH
slot, not a record.  P6a–P6d measure exactly that, at two independent parameter points.

★★ THE CLAIM THIS REFUTES, which sat in this repo's notes: *"`phase_wrap` is already on an absolute
wire — `:900-903` hoisted loop3's release out of the `embed` precisely so `unloop3` can read those
slots."*  The hoist is real and load-bearing, but it is about py:202's **second** component
(`table.vent`, the LOOKUP-output mask, band `helpBase + 3k`).  The wrap bit is not in that band —
P6c is the negative control that separates them.

⇒ A faithful py:316 needs a per-`(j,k)` classical record slot surviving from loop3 to unloop3, i.e.
`(W3a-2)·W3b` fresh slots.

★★★★★★ **THAT RECORD NOW EXISTS, AND py:316 IS TRANSCRIBED.**  `gidneyModAddBackRec`
(`Gidney2025Vocab.lean`) writes the wrap bit with `.measure q rslot` — an ABSOLUTE classical index
that `Circ.embed` does not shift — and `gLoop3` addresses it per `(j,k)` off `recBase`.
`gUnloop3Step` then builds the genuine `pw ⊕ npw` on the helper flag wire, which
`gidneyModAddBackRec`'s own conditional `X` has just reset to |0⟩.
⚠ THE PRICE THE REGISTER QUOTED WAS WRONG IN ONE RESPECT: it is NOT a qubit-layout change.
`St.q` and `St.c` are DISJOINT arrays (`GateLang.lean:855-858`), so the band costs ZERO QUBITS and
moves no existing base.  What made it LOOK like a layout change is that `Circ.wires` returns BOTH
indices of `.measure q c` (`:711-712`), so the repo's own `footprint` counted slots as wires — see
`Circ.qubitFootprint`, added for exactly this distinction, and the layout guard above.
★ PASS 1 is handed a slot NOTHING writes, so its XOR degenerates to `npw ⊕ 0 = npw` = py:290; one
gadget serves both passes without re-running the conditional block twice (which would have undone
optimization #5, `main.tex:978`). -/

-- ★★★★★★ P6a. **THE WRAP BIT NO LONGER LANDS IN THE PER-STEP SCRATCH.**  `gLoop3Step` now records
-- it to the ABSOLUTE `rslot`, so its writes to `3(ell+1)+2` are ZERO — where before the repair the
-- step wrote it once and `gLoop3` `(W3a-2)·W3b` times, overwriting every earlier push.
-- ⚠ Checked at TWO parameter points: a count that is a FORMULA, not a coincidence.
-- ★ THE ZERO IS THE POINT: it is what makes pass 2's `pw ⊕ npw` read two DISTINCT slots instead of
--   XOR-ing one slot with itself (which would be identically false — the deleted-correction trap
--   this register warned about).
#guard
  let slotsFor (w3 W3a W3b ell : Nat) : Nat × Nat :=
    let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", pAt 0),
                       ("dlogBase", 0), ("resBase", 60), ("addrBase", 180), ("ppBase", 200),
                       ("helpBase", 120), ("cb", 0)]
    let gs := 3 * (ell + 1) + 2
    let step := Circ.instantiate envD arrsD 900000 e
      (gc "gLoop3Step" [ v "w3", v "ell", v "modulus", v "dlogBase", v "resBase", v "addrBase"
                       , v "ppBase", v "helpBase", n2, n0, n0, v "recBase", v "cb" ])
    let whole := Circ.instantiate envD arrsD 900000 e
      (gc "gLoop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase", v "resBase"
                   , v "addrBase", v "ppBase", v "helpBase", n0, v "recBase", v "cb" ])
    ((measSlots e arrsD step).countP (· == gs), (measSlots e arrsD whole).countP (· == gs))
  let a := slotsFor 2 4 2 5
  let b := slotsFor 3 5 3 8
  rep s!"P6a scratch-slot writes AFTER the record repair — (w3=2,W3a=4,W3b=2,ell=5): step {a.1} whole {a.2} (want 0, 0); (3,5,3,8): step {b.1} whole {b.2} (want 0, 0)"
    (a.1 == 0 && a.2 == 0 && b.1 == 0 && b.2 == 0)

-- ★★★★★ P6b. AND `gUnloop3` OVERWRITES IT AGAIN — ONCE PER STEP, from its own `gidneyModAddBack`.
-- So `2·(W3a-2)·W3b` writes stand between loop3's push and pass 2's read.
-- ⇒ any `cif` in pass 2 reading `3(ell+1)+2` reads unloop3's OWN `not_phase_wrap`, so an XOR
--   against it would be `npw ⊕ npw = 0` — an ALWAYS-FALSE guard, i.e. the phase correction
--   DELETED.  That is strictly worse than the current wrong-but-firing guard.
--
-- ⚠★★★★★ THESE COUNTS WERE HALVED BY THE `gidneyCompare` Z-BASIS REPAIR, AND THAT IS A REAL
-- CROSS-DEFECT INTERACTION, NOT BOOKKEEPING.  This guard previously read `step = 2`,
-- `whole = 4·(W3a-2)·W3b`, because `gidneyCompare` ended in `Circ.mz (3n+2)` at `n := ell+1` — the
-- SAME slot.  That release is now a reversible `CX` uncompute (`Gidney2025Vocab.lean`, the
-- gidneyCompare entry), so the comparator no longer touches this slot at all.
-- ★ WHAT SURVIVES: `gidneyModAddBack`'s own `Circ.mz (3(bits+1)+2)` still writes it once per step,
--   so at least one overwrite still stands between the push and the read.  **P6's
--   UNREPRESENTABILITY CONCLUSION IS UNAFFECTED** — halving 2 to 1 does not make the slot readable.
-- ⚠ The lesson, recorded because it nearly went unnoticed: repairing one defect CHANGED A MEASURED
--   FACT underpinning another.  The build caught it only because this guard pins exact counts; a
--   guard asserting merely "≥ 1 overwrite" would have stayed green and gone stale.
#guard
  let cntFor (w3 W3a W3b ell : Nat) : Nat × Nat :=
    let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", pAt 0),
                       ("dlogBase", 0), ("resBase", 60), ("addrBase", 180), ("ppBase", 200),
                       ("helpBase", 120), ("cb", 0)]
    let gs := 3 * (ell + 1) + 2
    let step := Circ.instantiate envD arrsD 900000 e
      (gc "gUnloop3Step" [ v "w3", v "ell", v "modulus", v "dlogBase", v "resBase", v "addrBase"
                         , v "ppBase", v "helpBase", n2, n0, n0, n0, v "recBase", add (v "recBase") n1, v "cb" ])
    let whole := Circ.instantiate envD arrsD 900000 e
      (gc "gUnloop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase", v "resBase"
                     , v "addrBase", v "ppBase", v "helpBase", n0, n0, n0, v "recBase", v "cb" ])
    ((measSlots e arrsD step).countP (· == gs), (measSlots e arrsD whole).countP (· == gs))
  let a := cntFor 2 4 2 5
  let b := cntFor 3 5 3 8
  rep s!"P6b unloop3 rewrites the same slot — (2,4,2,5): step {a.1} whole {a.2} (want 1, {2*(4-2)*2}); (3,5,3,8): step {b.1} whole {b.2} (want 1, {2*(5-2)*3})"
    (a.1 == 1 && a.2 == 2 * (4 - 2) * 2 && b.1 == 1 && b.2 == 2 * (5 - 2) * 3)

-- ★★★★★ P6c. THE ATTRIBUTABLE NEGATIVE CONTROL — the hoist at `:900-903` fixed a DIFFERENT bit.
-- It made the LOOKUP-output release (`table.vent`, py:202's second component) land on the absolute
-- band `helpBase + 3k`, which `ventPhaseup` reads.  The wrap bit's slot `3(ell+1)+2` is NOT in that
-- band.  If it ever were, the "phase_wrap is already absolute" reading would be correct and this
-- guard would fail — which is exactly what makes it a control rather than a restatement.
#guard
  let w3 := 2; let W3a := 4; let W3b := 2; let ell := 5; let helpB := 120
  let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", pAt 0),
                     ("dlogBase", 0), ("resBase", 60), ("addrBase", 180), ("ppBase", 200),
                     ("helpBase", helpB), ("cb", 0)]
  let gs := 3 * (ell + 1) + 2
  let ventBand := (List.range (ell + 1)).map (fun b => helpB + 3 * b)
  let l3 := Circ.instantiate envD arrsD 900000 e
    (gc "gLoop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase", v "resBase"
                 , v "addrBase", v "ppBase", v "helpBase", n0, v "recBase", v "cb" ])
  let written := measSlots e arrsD l3
  -- the vent band IS written (the hoist works) …
  let ventWrites := ventBand.map (fun s => written.countP (· == s))
  rep s!"P6c wrap slot {gs} in the hoisted vent band {ventBand}? {ventBand.contains gs}; per-band writes {ventWrites}"
    -- … and the wrap slot is NOT one of them: two different mechanisms, one fixed and one not.
    (!ventBand.contains gs && ventWrites.all (fun c => c == (W3a - 2) * W3b))

-- ★★★★ P6d. AND THE GUARDED BODY CLOBBERS ITS OWN GUARD SLOT.  `gidneyCompare (ell+1)` ends with
-- `Circ.mz (3(ell+1)+2)`, so the `cif`'s body writes the very slot the `cif` branched on.
-- Harmless for THIS step (`runAt` reads the slot once, before running the body) and fatal for any
-- later reader — a second reason `3(ell+1)+2` cannot serve as a record.
#guard
  let w3 := 2; let ell := 5
  let e : VarEnv := [("w3", w3), ("ell", ell), ("modulus", pAt 0), ("dlogBase", 0), ("resBase", 60),
                     ("addrBase", 180), ("ppBase", 200), ("helpBase", 120), ("cb", 0)]
  let gs := 3 * (ell + 1) + 2
  let step := Circ.instantiate envD arrsD 900000 e
    (gc "gUnloop3Step" [ v "w3", v "ell", v "modulus", v "dlogBase", v "resBase", v "addrBase"
                       , v "ppBase", v "helpBase", n2, n0, n0, n0, v "recBase", add (v "recBase") n1, v "cb" ])
  let rec bodyOfGuard : Circ → List Nat
    | .cif c b => if c.eval e arrsD == gs then measSlots e arrsD b else bodyOfGuard b
    | .seq a b => bodyOfGuard a ++ bodyOfGuard b
    | .embed _ b | .ctrl _ b | .inv b => bodyOfGuard b
    | .ite _ a b => bodyOfGuard a ++ bodyOfGuard b
    | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => bodyOfGuard b
    | _ => []
  let inner := bodyOfGuard step
  rep s!"P6d the cif body writes its own guard slot {gs}: {inner.contains gs} ({inner.countP (· == gs)}x of {inner.length} writes)"
    (inner.contains gs)

/-! ## §6b. THE MEASUREMENT BASIS — invisible to `runOn`, so guarded on the EMITTED GATES

`Circ.runAt` treats `H` as the IDENTITY (GateLang.lean:881). So `H q ⨾ mz q` — an X-basis
measure-and-clear — and a bare `mz q` have **the same bit-value semantics**, and not one of this
file's value guards, reference models, or end-to-end runs could ever have told them apart. That is
why every `mx_rz` sat here as a Z-basis `mzDescending` through four audits.

The distinction is not cosmetic. After a lookup, the output register is ENTANGLED with the address;
a Z-basis measurement of it COLLAPSES the address (GidneyPrograms.lean:1768-1772 calls exactly this
fatal, and `ge2021Unlookup` exists because of it). main.tex:1289-1291 says `mx_rz` /
`del_measure_x` measure **in the X basis**.

★ THE OBLIGATION: partition the measurement sites BY BAND. On a band a lookup wrote, every `mz`
must be X-basis. On a band py `del_by_equal_to(0)`s — asserted already zero, entangled with
nothing — the Z-basis form is the faithful one. Both directions are pinned below, so making the
*wrong* sites X-basis fails just as loudly as making none of them.

⚠ HONEST SCOPE, NOT CLOSED BY THIS SECTION: the Gidney adder's own measured carry release
(`gidneyMeasInteriorRev`/`gidneyMeasFirstRev`, GidneyPrograms.lean:109-120) is Z-basis. Those
gadgets are welded gate-for-gate to `GidneyModAddReg.gidneyModAddRegMeasured`, a PROVEN repo
object, and changing them is a change to that object, not to this transcription. The guards below
MEASURE that residual (they count the Z-basis carry sites) rather than leaving it to be inferred. -/

/-- `(X-basis, bare)` measure-and-reset counts on a wire set: an `Instr.mz q` is X-BASIS exactly
    when the instruction immediately before it is `Instr.H q`. -/
private def xzOn (ws : List Nat) (l : List FormalRV.Shor.Program.GidneyWeld.Instr) : Nat × Nat :=
  (l.zip (FormalRV.Shor.Program.GidneyWeld.Instr.X 0 :: l)).foldl
    (fun acc p =>
      match p.1 with
      | .mz q =>
          if ws.contains q then
            match p.2 with
            | .H q' => if q == q' then (acc.1 + 1, acc.2) else (acc.1, acc.2 + 1)
            | _     => (acc.1, acc.2 + 1)
          else acc
      | _ => acc) (0, 0)

-- ★★★★★ `gLoop1`: the lookup-output band is X-BASIS, the carry band is not.
-- ORACLE, read off the PYTHON rather than off this code: py:122-125 does `W1` lookups, each
-- releasing a `D`-wire output — so `W1·D` X-basis releases and NOT ONE bare `mz` on that band.
-- The Gidney adder's `D-1` carry releases per window are the measured residual named above.
#guard
  let W1 := 3; let w1 := 2; let D := 6
  let expB := 0; let dlogB := 40; let addrB := 100; let ppB := 120
  let e : VarEnv := [("W1", W1), ("w1", w1), ("D", D), ("expBase", expB), ("dlogBase", dlogB),
                     ("addrBase", addrB), ("ppBase", ppB), ("tOff", 0), ("cb", 0)]
  let l := FormalRV.Shor.Program.GidneyWeld.flatC arrsD e
    (Circ.instantiate envD arrsD 400000 e
      (gc "gLoop1" [ v "W1", v "w1", v "m", v "D", v "expBase", v "dlogBase", v "addrBase"
                   , v "ppBase", v "tOff", v "cb" ]))
  let outBand := (List.range D).map (fun k => dlogB + 3 * k)          -- the lookup wrote these
  let carryBand := (List.range D).map (fun k => dlogB + 3 * k + 2)    -- the adder's own ancillas
  let out := xzOn outBand l
  let carry := xzOn carryBand l
  rep s!"gLoop1 measurement basis: lookup band (X,Z) = {out} want ({W1 * D},0); carry band {carry} want (0,{W1 * (D-1)})"
    (out == (W1 * D, 0) && carry == (0, W1 * (D - 1)))

-- ★★★★★ `gLoop3`: the two bands carry DIFFERENT python statements, and the guard separates them.
--   `helpBase + 3k`   — the keystone's read register, written by `lookupPP` every step.
--                       py:197 `Q_helper -= table[Q_l]` ⇒ `mx_rz`. X-BASIS, (W3a-2)·W3b·(ell+1).
--   `helpBase + 3k+1` — the VALUE wires. TWO different python statements land here:
--                       py:207 `push_uncompute_info(Q_helper.mx_rz())` — X-BASIS, once per round;
--                       py:209 `Q_helper.del_by_equal_to(0)`          — Z-BASIS, once, at the end.
-- ⚠ A program that X-basis-measured EVERYTHING would fail the second clause. That is the point:
-- `del_by_equal_to` is a deallocation of an asserted-zero register, not a measurement-based
-- uncompute, and turning it into one would be a different (and wrong) circuit.
#guard
  let w3 := 2; let W3a := 4; let W3b := 3; let ell := 5; let i := 0
  let dlogB := 0; let resB := 60; let helpB := 120; let addrB := 180; let ppB := 200
  let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", pAt i),
                     ("dlogBase", dlogB), ("resBase", resB), ("addrBase", addrB),
                     ("ppBase", ppB), ("helpBase", helpB), ("cb", 0)]
  let l := FormalRV.Shor.Program.GidneyWeld.flatC arrsD e
    (Circ.instantiate envD arrsD 900000 e
      (gc "gLoop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase", v "resBase"
                   , v "addrBase", v "ppBase", v "helpBase", n0, v "recBase", v "cb" ]))
  let readBand := (List.range (ell + 1)).map (fun k => helpB + 3 * k)
  let valBand := (List.range (ell + 1)).map (fun k => helpB + 3 * k + 1)
  -- ★★★ THE WRAP-BIT FLAG. py:201 `phase_wrap = Q_helper[-1].mx_rz()` is an X-BASIS release too,
  -- and this band is where the keystone puts it. §6b originally partitioned only the read and
  -- value bands, so the FOUR python `mx_rz` sites on the wrap bit (py:201, :242, :288, :314) sat
  -- outside every guard while G1 was reported closed. One release per keystone call, X-basis.
  let flagBand := [helpB + 3 * (ell + 1) + 2]
  let rd := xzOn readBand l
  let vl := xzOn valBand l
  let fg := xzOn flagBand l
  rep s!"gLoop3 measurement basis: read band {rd} want ({(W3a-2) * W3b * (ell+1)},0); value band {vl} want ({(W3a-2) * (ell+1)},{ell+1}); wrap-bit flag {fg} want ({(W3a-2) * W3b},0)"
    (rd == ((W3a - 2) * W3b * (ell + 1), 0)
      && vl == ((W3a - 2) * (ell + 1), ell + 1)
      && fg == ((W3a - 2) * W3b, 0))

-- ★★★★★ `gUnloop3`'s CLOSING PAIR is the sharpest instance of the distinction, because the two
-- statements are ADJACENT in the python and differ only in basis:
--   py:324 `Q_helper.del_by_equal_to(0)`  → Z-basis, on `helpBase + 3k+1`
--   py:325 `mx = Q_unresult.del_measure_x()` → X-basis, on `resBase + 3k+1`
-- and py:326-329 CONSUMES `mx` (`phase_corrections_for_mx(mx)`), so the X-basis nature of the
-- second is what the next statement is built on.
#guard
  let w3 := 2; let W3a := 4; let W3b := 2; let ell := 5; let i := 0
  let dlogB := 0; let resB := 60; let helpB := 120; let addrB := 180; let ppB := 200
  let e : VarEnv := [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", pAt i),
                     ("dlogBase", dlogB), ("resBase", resB), ("addrBase", addrB),
                     ("ppBase", ppB), ("helpBase", helpB), ("cb", 0)]
  let l := FormalRV.Shor.Program.GidneyWeld.flatC arrsD e
    (Circ.instantiate envD arrsD 900000 e
      (gc "gUnloop3" [ v "w3", v "W3a", v "W3b", v "ell", v "modulus", v "dlogBase", v "resBase"
                     , v "addrBase", v "ppBase", v "helpBase", n0, n0, n0, v "recBase", v "cb" ]))
  let helpVal := (List.range (ell + 1)).map (fun k => helpB + 3 * k + 1)
  let resVal := (List.range (ell + 1)).map (fun k => resB + 3 * k + 1)
  let hv := xzOn helpVal l
  let rv := xzOn resVal l
  rep s!"gUnloop3 closing pair: Q_helper del_by_equal_to {hv} want (0,{ell+1}); Q_unresult del_measure_x {rv} want ({ell+1},0)"
    (hv == (0, ell + 1) && rv == (ell + 1, 0))

-- ★★★ NEGATIVE CONTROL: the check can fail. `mzDescending` in the `del_measure_x` position — the
-- state of this file before 2026-07-28 — reports `(0, ell+1)` on that band instead of `(ell+1, 0)`.
#guard
  let ell := 5; let resB := 60
  let e : VarEnv := [("ell", ell), ("resBase", resB), ("cb", 0)]
  let flat (nm : String) (args : List GExpr) :=
    FormalRV.Shor.Program.GidneyWeld.flatC arrsD e
      (Circ.instantiate envD arrsD 200000 e (gc nm args))
  let band := (List.range (ell + 1)).map (fun k => resB + 3 * k + 1)
  let xb := xzOn band (flat "mxDescending" [add (v "ell") n1, add (v "resBase") n1, n3])
  let zb := xzOn band (flat "mzDescending" [add (v "ell") n1, add (v "resBase") n1, n3, v "cb"])
  rep s!"NEG: mxDescending on the band = {xb}, mzDescending = {zb} — the guard above separates them"
    (xb == (ell + 1, 0) && zb == (0, ell + 1))

/-! ## §6c. THE READOUT — adaptive angles that a `GExpr` table could not have supplied

The retired `gQftStage` read `idx "QftC" k`: a hash of the STAGE INDEX. main.tex:1598's angles are
"adaptively determined", i.e. functions of the MEASUREMENT RECORD, and `GExpr.eval` is pure over
`(VarEnv, ArrEnv)` — so the arity was wrong and NO binding of `QftC` could have been right.

The replacement takes the constant from CLASSICAL SLOTS (`gradLoadC`), which needs no new `Circ`
constructor: `cif c (CX flag t)` already means "XOR `flag` into `t` if classical bit `c`", and a
masked constant load is exactly that, one bit at a time. The guards below pin the three things
that makes true: WHICH slots each stage reads, that the readout carries NO static table at all,
and that the record actually SURVIVES the kickback adders. -/

/-- `(classical slot, CX target)` for every run-time masked-load bit. Matched BEFORE the generic
    `cif`, so `Circ.mz`'s `cif q (X q)` — whose body is an `X`, not a `CX` — never appears here. -/
-- ⚠ REPAIRED 2026-08-03 (see `rzCount`): the loop arms were missing, and `.embed` dropped its offset
-- while the reported TARGET is a qubit index.  The consumer at `:3428` sets `gradBase := 0`, which
-- masked the second defect; `gradKickbackC` (`:1266`) really does wrap the adder in an `embed`.
private def cifCXSites (env : VarEnv) (ae : ArrEnv) : Circ → List (Nat × Nat)
  | .cif c (.CX _ b) => [(c.eval env ae, b.eval env ae)]
  | .cif _ b | .ctrl _ b | .inv b => cifCXSites env ae b
  | .ite _ a b | .seq a b => cifCXSites env ae a ++ cifCXSites env ae b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => cifCXSites env ae b
  -- qubit target shifts; the classical slot follows `runAt`'s convention and does not.
  | .embed o b => (cifCXSites env ae b).map (fun p => (p.1, p.2 + o.eval env ae))
  | _ => []

-- ★★★★★ EACH STAGE'S CONSTANT IS THE MEASUREMENT RECORD, ALIGNED BY THE DERIVATION.
-- θ_j = −Σ_{i>j} m_i 2^{−(i−j+1)} turns, and a constant `C` added into a `g`-qubit gradient phases
-- the control by `−C/2^g` (main.tex:1610). Matching coefficients with `d := i−j`:
--     bit `g−d−1` of `C`  =  the outcome of qubit `j+d`,  for d = 1 … min(g−1, w−1−j).
-- So stage `j` must emit exactly those `(slot, target)` pairs — slot `base+j+d`, target
-- `gradBase + 3(g−d−1)` (the ADDEND wire; the gradient itself lives at `+3i+1`).
#guard
  let w := 6; let g := 5; let base := 400; let gradBase := 0
  let e : VarEnv := [("base", base), ("w", w), ("gradBase", gradBase), ("g", g), ("cb", 0)]
  let sitesAt (j : Nat) : List (Nat × Nat) :=
    cifCXSites e arrsD (Circ.instantiate envD arrsD 200000 (("k", j) :: e)
      (gc "gQftStage" [v "base", v "k", v "w", v "gradBase", v "g", v "cb"]))
  -- the load runs TWICE (load ; add ; unload), so each pair appears twice
  let wantAt (j : Nat) : List (Nat × Nat) :=
    let ds := (List.range (min g (w - j))).filter (fun d => d != 0)
    let one := ds.map (fun d => (base + j + d, gradBase + 3 * (g - d - 1)))
    one ++ one
  let bad := (List.range w).filter fun j => sitesAt j != wantAt j
  rep s!"readout stage j ↦ (slot, addend wire): {(List.range w).map (fun j => (j, sitesAt j))}; mismatches {bad}"
    (bad.isEmpty && (sitesAt 0).length == 2 * (g - 1) && (sitesAt (w - 1)).isEmpty)

-- ★★★★ ...AND THE STAGE INDEX IS LOAD-BEARING. A readout whose constant did not depend on the
-- record would emit the SAME pattern at every stage — which is precisely what the `QftC` hash of
-- `k` amounted to once its value was erased by `Circ.instantiate`.
#guard
  let w := 6; let g := 5; let base := 400
  let e : VarEnv := [("base", base), ("w", w), ("gradBase", 0), ("g", g), ("cb", 0)]
  -- ⚠ compared as LISTS, not as a hash: a fingerprint collision would weaken this silently.
  let sitesAt (j : Nat) : List (Nat × Nat) :=
    cifCXSites e arrsD (Circ.instantiate envD arrsD 200000 (("k", j) :: e)
      (gc "gQftStage" [v "base", v "k", v "w", v "gradBase", v "g", v "cb"]))
  let all := (List.range w).map sitesAt
  rep s!"readout stage patterns are pairwise distinct: {all.map (·.length)} pairs per stage"
    (all.eraseDups.length == w)

-- ★★★★★ THE READOUT READS NO STATIC TABLE AT ALL. `QftC` is deleted, not rebound: every operand
-- of every angle is a loop index or a classical slot the circuit itself measured. If any array
-- symbol reappeared here, an adaptive angle would once again be faked by static data.
#guard
  let names := ["gQftMeasure", "gQftStage", "gradKickbackC", "gradLoadC", "gGradientPrep"]
  let syms := (names.filterMap (fun nm => envD.find? (fun d => d.name == nm))).flatMap
    (fun d => d.body.arrSyms)
  rep s!"readout gadgets reference {syms.eraseDups} array symbols (want none)"
    (syms.isEmpty && names.all (fun nm => envD.any (fun d => d.name == nm)))

-- ★★★★★ THE MEASUREMENT RECORD SURVIVES THE KICKBACK ADDERS — the aliasing hazard §5 names.
-- `Circ.runAt` does NOT shift classical slots through `embed`, so the gradient adder's internal
-- `Circ.mz`s write slots `0, 3, …, 3g+2` wherever the gradient sits. The readout is the ONE place
-- a live record coexists with an adder, so those slots must miss `[expBase, expBase+w)`.
-- ⚠ This is what forces `gradBase = 0` and `expBase > 3·gradBits + 2` in `layoutD`. Without it the
-- record is silently corrupted, and `runOn` — which reports only qubits — cannot see it.
#guard
  let g (k : String) : Nat := (smallD.find? (fun q => q.1 == k)).map (·.2) |>.getD 0
  -- the slots ONE kickback writes, taken from the kickback ALONE so the two populations are
  -- separated by origin rather than by value (a value-based split cannot fail).
  let e := ("flag", 0) :: ("j", 0) :: ("wq", 4) :: smallD
  let adderSlots : List Nat :=
    (measSlots e arrsD (Circ.instantiate envD arrsD 200000 e
      (gc "gradKickbackC" [ v "gradBits", v "gradBase", v "flag", v "expBase", v "j"
                          , v "wq", v "cb" ]))).eraseDups
  let record (base : Nat) : List Nat := (List.range (g "mx")).map (fun k => base + k)
  let realBase := g "expBase"
  let overlapReal := adderSlots.filter (fun s => (record realBase).contains s)
  -- NEGATIVE CONTROL: an exponent placed low — inside the adder's slot range — DOES collide,
  -- so the disjointness above is a property of the LAYOUT, not of the check.
  let overlapBad := adderSlots.filter (fun s => (record 2).contains s)
  rep s!"kickback writes {adderSlots.length} slots, max {adderSlots.foldl max 0}; overlap with the record at expBase={realBase}: {overlapReal.length} (want 0); at base=2: {overlapBad.length} (want > 0)"
    ( overlapReal.isEmpty && !overlapBad.isEmpty && !adderSlots.isEmpty
      && g "gradBase" == 0 && g "expBase" > 3 * g "gradBits" + 2 )

/-! ## §6d. THE PHASEUP IS SEMANTICALLY CORRECT — the first phase claim in this file that is
     about MEANING rather than about which gates are present

Every other phase guard here asks "are the right gates emitted, on the right wires, under the
right classical controls". This one asks whether the emitted network COMPUTES THE RIGHT PHASE, and
it can, because the phaseup is DIAGONAL: the phase it applies to `|H,L⟩` is the parity of the CZs
whose two power-product controls are both satisfied, and a parity is a `Nat` computation. No
amplitudes, no density matrices — so `#guard` can reach it.

main.tex:1477  `Phaseup_T = ∏_l ∏_h CZ(H*_h, L*_l)^{Tbar[h][l]}`, with `H*_h = ∏_{i∈h} H_i`, so

    phase(|H,L⟩) = (-1)^( #{ (h,l) : CZ(ppLow+l, ppHigh+h) emitted, h ⊆ H, l ⊆ L } mod 2 )

and the paper's construction (main.tex:1473) makes that equal `(-1)^(T[H][L])`. THAT is the claim.
⚠ It is checked against the EMITTED GATE LIST, not against `tbarPack`'s definition — the CZs are
recovered from the instantiated circuit, so a wrong index in `maskedPhaseFlips`, a wrong band, or a
wrong transform all show up as a parity mismatch. -/

/-- The `CZ(a, b)` pairs a circuit emits. `Circ.CZ a b = ctrl a (Rz b 0)` (GateLang.lean:202). -/
-- ⚠ REPAIRED 2026-08-03 (see `rzCount`): loop arms were missing, and `.embed` dropped its offset
-- while BOTH reported indices are qubit wires.
private def czPairs (env : VarEnv) (ae : ArrEnv) : Circ → List (Nat × Nat)
  | .ctrl c (.Rz q _) => [(c.eval env ae, q.eval env ae)]
  | .cif _ b | .ctrl _ b | .inv b => czPairs env ae b
  | .ite _ a b | .seq a b => czPairs env ae a ++ czPairs env ae b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => czPairs env ae b
  | .embed o b =>
      (czPairs env ae b).map (fun p => (p.1 + o.eval env ae, p.2 + o.eval env ae))
  | _ => []

-- ★★★★★ THE EMITTED CZ NETWORK REALISES `(-1)^(T[H][L])`, AT EVERY ADDRESS.
#guard
  let bad := ([(1,1), (2,1), (2,2), (1,2), (3,2)] : List (Nat × Nat)).filterMap fun q =>
    let (kL, kH) := q
    let ppL := 100; let ppH := 200
    -- an arbitrary but FIXED table, independent of the circuit under test
    let T : Nat → Nat → Nat := fun h l => (h * 5 + l * 3 + h * l + 1) % 2
    let e : VarEnv := [("kL", kL), ("kH", kH), ("ppLow", ppL), ("ppHigh", ppH), ("tOff", 0)]
    let ae : ArrEnv := ("Tbar", tbarPack kL kH T) :: baseArrs
    let inst := Circ.instantiate envD ae 400000 e
      (gc "maskedPhaseFlips" [v "kL", v "kH", v "ppLow", v "ppHigh", v "tOff"])
    let czs := czPairs e ae inst
    -- the phase the EMITTED network applies to |H,L>
    let emitted (H L : Nat) : Nat :=
      (czs.filter (fun p =>
        let l := p.1 - ppL; let h := p.2 - ppH
        l &&& L == l && h &&& H == h)).length % 2
    let wrong := (List.range (2 ^ kH)).flatMap fun H =>
      (List.range (2 ^ kL)).filterMap fun L =>
        if emitted H L == T H L % 2 then none else some (H, L)
    if wrong.isEmpty && !czs.isEmpty then none else some (kL, kH, czs.length, wrong.take 3)
  rep s!"phaseup realises (-1)^T[H][L] at every address, 5 (kL,kH) settings; failures {bad}"
    bad.isEmpty

-- ★★★★ NEGATIVE CONTROL: the retired FIXTURE does not realise the table. If this ever passes,
-- the guard above has stopped depending on `Tbar` being the paper's transform.
#guard
  let kL := 2; let kH := 2; let ppL := 100; let ppH := 200
  let T : Nat → Nat → Nat := fun h l => (h * 5 + l * 3 + h * l + 1) % 2
  let e : VarEnv := [("kL", kL), ("kH", kH), ("ppLow", ppL), ("ppHigh", ppH), ("tOff", 0)]
  let mk (arr : Nat → Nat) : List (Nat × Nat) :=
    czPairs e (("Tbar", arr) :: baseArrs)
      (Circ.instantiate envD (("Tbar", arr) :: baseArrs) 400000 e
        (gc "maskedPhaseFlips" [v "kL", v "kH", v "ppLow", v "ppHigh", v "tOff"]))
  let phaseOf (czs : List (Nat × Nat)) (H L : Nat) : Nat :=
    (czs.filter (fun p => (p.1 - ppL) &&& L == p.1 - ppL && (p.2 - ppH) &&& H == p.2 - ppH)).length % 2
  let real := mk (tbarPack kL kH T)
  let fake := mk phaseAt                       -- the retired pseudo-random fixture
  let realOk := (List.range 4).all fun H => (List.range 4).all fun L => phaseOf real H L == T H L % 2
  let fakeOk := (List.range 4).all fun H => (List.range 4).all fun L => phaseOf fake H L == T H L % 2
  rep s!"NEG: paper transform realises T = {realOk}; the retired `phaseAt` fixture does = {fakeOk}"
    (realOk && !fakeOk)

/-! ### ★★★★★ WELL-FORMEDNESS: no gadget body may reference a variable it does not declare -/

-- THE DEFECT THIS EXISTS TO CATCH, which would otherwise have shipped silently:
-- `gUnloop3Step` was given a `ventOff` in its BODY while its `params` list still ended
-- `..., "tOff", "cb"`. `GExpr.eval` resolves an unbound `var` through
-- `((env.find? …).map (·.2)).getD 0` — SILENTLY ZERO. So every vent read band 0, the callers'
-- carefully distinguished `tOff` / `ventOff` / `ventA` were all discarded, and NOTHING failed:
-- not the build, not `callsWellFormed` (which checks ARITY, not SCOPE), not any value guard.
-- The P5 sweep caught it only because it asserted the parameter CHANGES THE CIRCUIT.
--
-- ★ GENERAL LESSON: in a DSL whose variable lookup has a TOTAL DEFAULT, a typo in a binder is
-- not a type error — it is a silent semantic change. Arity checks cannot see it; scope checks can.
#guard
  let bad := (envD ++ FormalRV.Shor.Program.Gidney2025Vocab.vocabGadgets).filterMap fun g =>
    let fv := (g.body.freeVars g.params).eraseDups
    if fv.isEmpty then none else some (g.name, fv)
  rep s!"gadget bodies reference only declared params; offenders = {bad}" bad.isEmpty

/-! ### ★★★★★ THE FOUR SILENT-FAILURE MODES OF THIS DSL

Every lookup in `GateLang` is TOTAL. That is four distinct ways for a wiring mistake to change
the program's meaning while every value guard keeps passing:

  1. unbound VARIABLE  → `GExpr.eval` `.var` returns `.getD 0`        (caught `ventOff`)
  2. unbound ARRAY     → `GExpr.eval` `.idx` returns `0`             (caught `Pm1`, defect D1)
  3. wrong ARITY       → `Circ.call` zips args to params, TRUNCATING (caught the 11-vs-12 guards)
  4. UNUSED param      → nothing checks it at all                    (caught `ventC`, defect D3)

Mode 4 is the one a `freeVars ⊆ params` check CANNOT see: containment holds vacuously when a
param is never mentioned. It is why "✅ P4 FIXED" sat in this file's header while `gUnloop3`'s
cleanup phaseup still read `tOff`. All four are now obligations, and they run over the TOP-LEVEL
definitions too — `gOnePrime` is not a `GadgetDef`, so the gadget-only checks never saw it. -/

private def allGadgets : GadgetEnv :=
  envD ++ FormalRV.Shor.Program.Gidney2025Vocab.vocabGadgets

private def topLevel : List (String × Circ) :=
  [("gOnePrime", gOnePrime (lit 0)), ("gApproxModexp", gApproxModexp), ("gShor", gShor)]

-- MODE 2. Every array symbol reachable from the top level resolves in the ArrEnv actually used.
#guard
  let ae := ("Tanf", tableAt 2 9 2 2 2 4 4 8 3 20 16 8 233) :: baseArrs
  let syms := ((topLevel.map (fun p => p.2.arrSyms)).flatten
              ++ (allGadgets.map (fun g => g.body.arrSyms)).flatten).eraseDups
  let unbound := syms.filter fun s => (ae.find? (fun p => p.1 == s)).isNone
  rep s!"MODE 2 — unbound array symbols (silently 0): {unbound}" unbound.isEmpty

-- MODE 3. Every call site's arity equals its gadget's.
#guard
  let bad := (topLevel.map (fun p => p.2.badCalls allGadgets)).flatten
             ++ (allGadgets.map (fun g => g.body.badCalls allGadgets)).flatten
  rep s!"MODE 3 — call sites whose arity != params (List.zip TRUNCATES): {bad}" bad.isEmpty

-- MODE 1. No body references a variable it does not declare.
-- ⚠⚠ THE PARENTHETICAL HERE USED TO PROMISE A CHECK THAT DID NOT EXIST: it said top-level defs
-- "are checked against `envD`'s keys", and nothing in the file did that — MODE 1 iterated
-- `allGadgets` only, while the §-header claimed all four modes "run over the TOP-LEVEL
-- definitions too". MODE 2 and MODE 3 did; MODE 1 did not. It does now, against the keys the
-- driver is actually instantiated with, so a typo in `gOnePrime`/`gApproxModexp`/`gShor` — the
-- three defs no gadget-level check can see — is caught instead of reading as wire 0.
-- ★ MODE 4 is gadget-only BY CONSTRUCTION, not by omission: it asks whether a DECLARED parameter
-- is used, and a top-level `def` declares none. Stated so the asymmetry is not read as a gap.
#guard
  let bad := allGadgets.filterMap fun g =>
    let fv := (g.body.freeVars g.params).eraseDups
    if fv.isEmpty then none else some (g.name, fv)
  -- the driver's own environment: every variable the top-level defs may legitimately read
  let envKeys := (smallD.map (·.1) ++ rsaD.map (·.1)).eraseDups
  let badTop := topLevel.filterMap fun p =>
    let fv := ((p.2.freeVars []).eraseDups).filter (fun x => !(envKeys.contains x))
    if fv.isEmpty then none else some (p.1, fv)
  rep s!"MODE 1 — undeclared vars (silently 0): gadgets {bad}, top-level {badTop}"
    (bad.isEmpty && badTop.isEmpty)

-- MODE 4. Every DECLARED parameter is USED. This is the check that `freeVars ⊆ params` cannot
-- do, and the one that would have caught `ventC` — and `gQftStage`'s unused `gradBase`.
-- ★ THE ALLOWLIST IS PART OF THE OBLIGATION, NOT AN ESCAPE FROM IT. Each entry states WHY the
-- parameter is dead, and an entry is only legitimate when deadness is FORCED by the DSL:
--   • `cb` in the MEASUREMENT gadgets is vestigial because `Circ.mz q = measure q q ; cif q (X q)`
--     derives the classical slot from the WIRE INDEX — there is no separate classical base to
--     direct, so no caller can ever influence it. Kept in the signature for call-site uniformity.
--   • `pA/cA/pB/cB` in the two `Gidney2025Paper` PAIR gadgets are cost-ledger fixtures: those
--     gadgets exist to be COUNTED, and the moduli never enter a counted gate.
-- Anything NOT on this list is dead WIRING and a defect — which is how `gQftStage`'s unused
-- `gradBase` surfaced: the readout declared a phase-gradient register and never touched it.
private def deadParamAllow : List (String × String) :=
  [ ("measureAll","cb"), ("gidneyMeasLastRev","cb"), ("gidneyMeasInteriorRev","cb")
  , ("gidneyMeasFirstRev","cb"), ("mzDescending","cb"), ("contigReduceGate","cb")
  , ("pLoop4Pair","pA"), ("pLoop4Pair","cA"), ("pLoop4Pair","pB"), ("pLoop4Pair","cB")
  , ("pUnloop3Pair","pA"), ("pUnloop3Pair","cA"), ("pUnloop3Pair","pB"), ("pUnloop3Pair","cB") ]

#guard
  let bad := allGadgets.filterMap fun g =>
    let used := g.body.freeVars []
    let dead := g.params.filter fun p =>
      !(used.contains p) && !(deadParamAllow.contains (g.name, p))
    if dead.isEmpty then none else some (g.name, dead)
  rep s!"MODE 4 — declared-but-unused params (dead wiring): {bad}" bad.isEmpty

end FormalRV.Shor.Program.Gidney2025Direct
