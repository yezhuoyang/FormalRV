# NEXT SESSION — consolidate QParamPPM / QParamSpecPPM until every `.qppm` Example is formalised

## ★★★ THE KEY INSIGHT — READ THIS BEFORE PLANNING ANYTHING

**The `.prog` specs are already proved (and where they are not, you may ASSUME them proved).
A `.qppm` is COMPILED from its `.prog`. So proving a `.qppm` spec is NOT a from-scratch proof —
it is a TRANSPORT.**

The shape you are looking for is one theorem, applied mechanically to every gadget:

```
    ⊢ prog_spec  g              -- GIVEN (proved in QParamSpec, or assumed)
    ⊢ toPPMSymN preserves semantics of g, up to synthEps        -- PROVE THIS **ONCE**
    ────────────────────────────────────────────────────────────
    ⊢ qppm_spec  g                                              -- for EVERY g, mechanically
```

Do **not** re-derive `assumes`/`ensures` per gadget. The emitter already transfers those clauses
verbatim, and that is correct: `Circ.toPPMSymN` compiles the SAME circuit, so the states a gadget
assumes and ensures are unchanged by lowering. What the PPM layer adds is only the error term.

**The elegant target: a single `transport` lemma of roughly this form.**

```
theorem qppm_spec_of_prog_spec
    (g : Gadget) (h : progSpecHolds g) :
    qppmSpecHolds (compile g)  -- same assumes/ensures, `within ‖·‖ ≤ synthEps-sum`
```

Every one of the ~217 units then discharges by `exact qppm_spec_of_prog_spec _ (by prog_pin)`.
If you find yourself writing per-gadget quantum reasoning, **stop — you have taken the wrong route.**
This mirrors `corpus-rail-and-driver-exist` §12c (the TRANSPLANT driver), which did exactly this for
another layer and cut a 103-line hand recipe to 46. Look there first.

The compilation is in three total passes, all structure-preserving (loops stay loops, calls stay
calls) — so the transport should decompose the same way:

| pass | what it does | error introduced |
|---|---|---|
| `compileGates` | gate leaf → its Pauli rotations (verified `GateDictionary`) | **none** — exact |
| `injectT` | π/2 → `frameP`; π/4 → `frameC`; π/8 → T-injection | **none** — see below |
| `synthesise` | parametric/fine angle → `ppmRot` | **`synthEps` — the only source** |

---

## Where things stand

### ✅ Solid — build on these

- **`Circ.toPPMSymN` is the correct arrow** and is structure-preserving. **NEVER use
  `PPMSymN.eventsIn` to build an artifact** — it INLINES (Grover: 7 gadgets/11 loops → 0/0).
- **PPM has no rotation instruction.** All 1165 rotations are gone from the corpus. Only joint
  Pauli measurements, `prepare`, frame updates, `ppmrot`, calls, loops. The emitter refuses to
  write a file containing a `rot`, with a self-test proving the gate fires (8/8).
- **T-injection is CORRECT** — `.recycle_design/validate_t_injection.py`, 40 branches over 10
  inputs, all yield `T|ψ⟩` up to phase with the ancilla unentangled and probabilities summing to 1.
  Negative control fires (removing the S correction breaks 2 of 4 branches). `2c36ff90`
- **The error model is right and was corrected once:** a distilled `|T⟩` is PERFECT, so injection is
  EXACT and π/2, π/4, π/8 all compile with zero error. A Toffoli-only gadget approximates NOTHING.
  Error enters ONLY where a rotation has no exact Clifford+T form
  (`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`) — i.e. `ppmRot`, and only `ppmRot`.
  `fa1f3fd8`
- **Two error policies, both in `FormalRV/QParamSpecPPM/SynthError.lean` (builds clean):**
  - §1 **truncation**, `synthEps k = π/2^k` — PROVED (`dropRotationError_le` + `prod_dist_le` +
    `aqft_circuit_error_le`), and validated with qiskit on ≤9-qubit circuits: 18 configurations,
    all hold, tightest ratio 0.9996, negative control violates it. Loose by exactly 2×. `8ba3c4af`
  - §2 **Ross–Selinger**, `structure RSPolicy`, `eps t ≤ 2^(−(t−K)/3)` — ASSUMED (owner's ruling:
    assume it, don't prove it). Carried as a HYPOTHESIS not an `axiom`, because `#verify_clean`
    fails on custom axioms. Ships `rs_bound_antitone` and a satisfiability witness
    `RSPolicy.tight`. `d8e13c20`
- **The register split**, all load-bearing: `PFactorS.reg = q | anc`, `CSite.reg = c | m`.
  `@ shift(k)` offsets `q` sites and NOT `anc` ones — an injection ancilla in `q` would move into
  another gadget's data. Pinned: under offset 40, `q[2] → 42`, `anc[0] → 0`.
- **Counting is right** (hand-verified): one CX = 9 frame updates; one CCX = 14 meas, 20 frame,
  7 magic. `PPMCounts` resolves calls through a memo FIXPOINT and detects recursion via the CALL
  GRAPH (not the memo — after the fixpoint a recursive gadget IS in it).

### ⚠ Open defects — fix in this order

1. **`CheckQppmSpecs.lean` tests the OLD rule** (`within == magicT·epsT`). Correct it to `synthEps`.
   It should expect `within` on exactly the 4 `ppmrot`-bearing files and NOWHERE else.
2. **⚠⚠ THE ARTIFACTS DO NOT ROUND-TRIP.** Measured: `10_DJ` 264→256 lines, `20_Grover` 348→325,
   `40_Lookup` 141→113, `cuccaro` 465→441 on parse-then-re-render. **Root cause: the emitter's gate
   compares only `back.gadgets.length != gs.length` — a gadget TALLY, not text.** Strengthen it to
   require `render(parse(text)) == text` and fix whatever the reader drops. Until this is fixed the
   spec numbers describe a different program than the one on disk. `03419939`
3. **`synthEps` is unbound in the artifacts** — it prints as `synthEps[e]`, an array parameter. Bind
   it to §1 or §2 of `SynthError.lean` and say which in the file.
4. **Ross–Selinger has no numerical corroboration.** qiskit ships Solovay–Kitaev
   (`O(log^3.97(1/ε))`, not RS's `3·log₂`), so SK can only test RS as an OPTIMALITY claim (RS must
   be no worse than any achieved synthesis). My probe failed — `SolovayKitaevDecomposition.run`
   wants a gate matrix, and my first version reported a PASS after ZERO comparisons ran. Deleted
   rather than committed. Needs gridsynth or pyzx.
5. **Quantum control** — `50_Shor` and `Exercise/Shor` are the only 2 of 16 that do not compile.
   ONE site each, shape `ctrl a (embed off (call …))`. The QFT rung `ctrl a (Rz b k)` DOES compile
   (GE2021 has 9 controls and passes). `Core/ControlCompile.lean` has `BaseUCom.control` — total,
   structural, no ancilla, `CNOT ↦ CCX` + Barenco ABC — but at the `BaseUCom` layer, not `Circ`.
   Closing it means synthesising controlled variants of the callee and everything it calls.
6. **`magicCount`'s `call` arm returns 0** — a documented under-count. `PPMCounts.countsWith`
   supersedes it; consider deleting `magicCount` by consumer count.

---

## The corpus

`FormalRV/PPM/Examples/*.qppm` — **14 files, 217 units**. Sources moved this session to
`FormalRV/QParamSpec/Corpus/<Subject>/*.prog`; `Exercise/programs/*.prog` emit with an `ex_` prefix
(the two lineages share names and would collide). `cuccaro`/`gidney`/`modmult` are gadget
LIBRARIES with no top-level program — legal, and labelled `bound: library-no-entry-point` so their
all-zero top-level counts are not mistaken for real claims.

Regenerate with `LEAN_NUM_THREADS=4 lake env lean --run scripts/EmitQppmExamples.lean`.
Census with `scripts/CompileAllProgs.lean` (14/16). Check with `scripts/CheckQppmSpecs.lean`.

---

## ⚠ Traps this session actually hit — do not re-pay for these

- **`lake env lean --run` READS STALE OLEANS.** `lake build` the changed modules FIRST. Cost me
  three wrong measurements, including one where an emitted file "didn't change" because the printer
  hadn't been rebuilt.
- **`lake build … | tail` reports TAIL's exit code.** A FAILED build announced "exit 0". A trailing
  `echo` does the same thing.
- **Python heredocs eat `\n` / `\r` / `\t`.** One injected a literal newline INSIDE a Lean string
  literal and a raw CR into a source file. **Use the Edit/Write tools for Lean source**, not
  `python3 - <<'PY'`.
- **A missing source read as EMPTY TEXT** and the emitter wrote nothing while reporting nothing.
- **Other sessions restructure the tree while you work.** The corpus moved mid-session and broke
  `10_DJ.prog`'s `use 01_primer.prog` (now `../Primer/`). `git log -3` before blaming yourself.
- **NINE splitter bugs** of one class: splitting on a delimiter that occurs inside the field.
  `parseCall` on `(`, `parseFor` on `<`, `ppmrot` on `)`, `frame(` on `)`. Depth-match.
- **A check that cannot fail is not a check.** Every gate here ships a self-test showing it FIRING.
  I still shipped one vacuous probe (passed after zero comparisons) — the discipline is not
  optional.
- **Precedence.** `·` binds tighter than `+`: `7+(n-3)·7·epsT` and `2^14+…` were well-formed and
  meant something else. Parenthesise derived expressions.

---

## Suggested order

1. Fix the round-trip (defect 2) — everything downstream is untrustworthy until then.
2. Correct the checker to `synthEps` (defect 1), get it GREEN on all 217 units.
3. **Then the transport theorem** — the ★★★ item. That is the real goal; 1 and 2 are the
   preconditions for being able to trust it.
4. Bind `synthEps` (defect 3).
5. Lean-prove the T-injection identity (simulation says it is true — `2c36ff90` has the exact
   statement and convention: `P_θ = exp(-iθP)`, so `P_{π/8}` is `T` up to global phase).
