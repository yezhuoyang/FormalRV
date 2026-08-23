# NEXT SESSION PROMPT — 2026-08-15

Paste everything below the line.

---

Read `.refactor/HANDOFF_2026-08-14b.md` in full first. It supersedes the BLOCKER and OPEN-WORK
sections of `.refactor/HANDOFF_2026-08-14.md`; that older document's **INVARIANTS**, **BEFORE YOU
PROVE** and **TRAPS** sections still apply and are not repeated.

⚠ **Treat both as claims to verify, not facts.** Last session refuted two of the handoff's own
load-bearing claims — and both were difficulty estimates that no one had checked against the tree:

* it said the lowering's domain has an irreducibly *semantic* conjunct. It does not; control/body
  disjointness is a decidable check on the **source**, and the compiler is total on well-formed
  input.
* it said DJ's `S` needs `H^{⊗n}` applied to a signed superposition — *"new mathematics, not
  assembly."* DJ never builds such a state: the target sits in `|−⟩`, so every oracle `CX` is phase
  kickback and the state stays a **product**. And the kickback lemma is already proved in the tree
  (`f_to_vec_H_CNOT`, `Core/PadAction/PadActionComposite/ChainValidationAndCCXPrefix.lean:55`).

The pattern: the survey classified by SYNTAX ("the program contains `H^{⊗n}`") and inferred the
hardest possible semantics. Grep before you believe a difficulty estimate.

## THE THREE STANDING GOALS (owner's words, unchanged)

1. **Keep simplifying and consolidating the SYNTAX.** Wire maps (`@`), one conditional form per
   kind, declared gadget widths, explicit loop bounds. Every exercise and every parametric program
   must follow that one core design — no exceptions, no per-program dialects.
2. **Keep consolidating and normalising the SPEC design.** Every exercise and every parametric
   program states its spec in the same canonical form (`GadgetSpec`, W/S/A/R/N) against the fixed
   language.
3. **Thoroughly work out the end-to-end semantic correctness proof of all five exercises.** This is
   the deliverable. The exercises are the training ground: proving them teaches the solid proof
   strategy and keeps refining the design, so that the real Gidney-paper proof becomes approachable.
   Expect the design to change as you prove — that feedback is the intended mechanism, not a failure.

## ★ PRIORITY 1, BEFORE ANYTHING ELSE: FINISH DJ

`FormalRV/QParamSpec/DJ.lean` §12. **4 of 9 obligations are discharged and `#verify_clean`-accepted:**
`loopsLiveSource`, `loopsLive`, `lowers`, `R_holds`. Five remain. Do them in this order.

### (a) `N_refuted` — smallest, do it first to warm up the Born machinery
Refute `dj_S` at `djEnvOverflow` (`n = 1`, `a = 2`, `rec = 2`, `dim = 4`). At that point bit 0 of
`a` is clear, so the oracle emits NO `CX`; the two `H`s on wire 0 cancel (`H_H_eq_one`); wire 0
stays `|0⟩`; the `cif` never fires; the record reads `0` with probability `1`. `dj_S` demands `0`
because `a ≠ 0`. One concrete `dim = 4` Born computation.

### (b) `S_holds` — the main one, and it is COMPOSITION, not new mathematics
The whole argument is per-wire because the state never entangles:

    target prepared in |−⟩  ⇒  each oracle CX i n is phase kickback
    wire i undergoes  H · Z^{a_i} · H  =  X^{a_i}  ⇒  wire i ends in |a_i⟩
    mzRecord i then copies a_i into rec+i and resets wire i to |0⟩
    ⇒ the record band reads a, and is all-zero iff a = 0

Every ingredient exists — do **not** rebuild any of them:

| need | already in the tree |
|---|---|
| phase kickback | `f_to_vec_H_CNOT` (`ChainValidationAndCCXPrefix.lean:55`) — specialise at `f c = true` |
| `H · Z · H = X` | `H_Z_H_eq_X` (`SevenTPhaseCancellation.lean:260`), basis form `f_to_vec_H_Z_H` |
| `H · H = 1` | `H_H_eq_one` (`CCXToffoliComplete.lean:638`) |
| the H band, peel + injectivity | `FormalRV/QParam/Ex1_ParallelH.lean` §3/§4 |
| Born read-off | `CircBornRail`: `trace_pureOf`, `trace_outerOf_delta`, `totalWeight_pureOf`; §3 of `Spec/DJ.lean` already generalises `outcomeProb` to a band and proves agreement at one wire |

### (c) `A_holds` — falls out of (b)
Same product-state argument: inputs returned to `|0⟩` (that is `mzRecord`'s reset), target still in
`|−⟩`, and `A3` says the target is **not** `|0⟩`. `A3` is documented in-file as not independent of
`A2`; keep it anyway, its documentary role is the point.

### (d) `N_moves_holds` — two `dim = 8` instances of (b), plus `CB ≠ CC`
The `CB ≠ CC` conjunct is the one not implied by `S`; it says the parameter `a` is live in the
gates rather than only in the spec's right-hand side.

### (e) `R_depth_holds` — independent of all the above
Two conjuncts. The first (the `opSupports` non-vacuity clause) is provable **today** by the same
composition argument as `lowers`. Only the depth equation needs the ASAP scheduler: depth is
independent of `n` because the H / measure / fixup layers act on pairwise-disjoint wires and
collapse, while the oracle's `p` CNOTs all share the target and cannot.

**When all nine are proved, assemble `DJObligations` and instantiate `djSpec`** — the four §8 payoff
theorems then stop being statements about a hypothesis. Until then `§11`'s ledger item 8 stands.

## TOOLING — DO NOT REACH FOR `lake build`

Whole-tree builds cost **45 minutes**. Last session lost most of its time to them.

* **Iterate with the Lean LSP**, not the build: `lean_diagnostic_messages` for a file's errors,
  `lean_goal` for the proof state at a line, `lean_multi_attempt` to try tactics without editing.
  Seconds, not minutes.
* ⚠ If the LSP says *"Imports are out of date"*, one `lake build <the changed dependency>` fixes it.
  That is the only routine reason to build.
* `lake build <single module>` to confirm a file is genuinely green (`FormalRV.QParamSpec.DJ` ≈ 20-40 s).
* Whole-tree `lake build` **only** when closing out, and report the wall clock with the verdict —
  a fast "N jobs" green is a cache replay, not a build.
* ⚠ Never edit files while a build is running. That produced false reds.

## WHAT LANDED LAST SESSION THAT YOU SHOULD USE, NOT REBUILD

`FormalRV/QParamSpec/Norm.lean` §1b is now the **compilation domain algebra** — introduction rules for
"this term compiles", one per constructor, all `#verify_clean`-accepted, all ∀ in circuit /
dimension / environment / offset, loops at an ABSTRACT trip count:

  leaves · `lower_seq` (+ equational `lower_seq_eq`) · `lower_cif` · `lower_embed` · `lower_ite`
  · **`lower_ctrl_of_fresh` (TOTAL, side condition on the SOURCE)** · `lower_ctrl_Rz`
  · the three source loop forms · the three ELABORATED unrollings (`lower_unrollAsc`,
  `lower_unrollHead`, `lower_unrollDown`) · `lower_{call,inv,prim}_never`

plus `control?_isSome_of_fresh` (the preservation lemma that discharges the compiler's per-leaf
support test from source-level freshness), `loopsRun_of_isGround`, and the resource lemmas
`cost_add_eq` / `foldl_const_cliff` / `foldl_guard_cost`.

⚠ `cost_add_eq` is deliberately **not** `@[simp]`: it distributes `+` into components and must not
fire until the fold lemmas have rewritten at `Cost` level. The three-pass ordering in `dj_R_holds`
is forced; copy it.

## OPEN DEFECTS — do not let these close by assertion

1. **Gadget inlining does not terminate.** When `Circ.place` refuses, `GateLang.lean:1528`'s
   `.getD` returns the call UNCHANGED, so no rank measure decreases and
   `Descent/CallInv.lean:305` `expand1_rank` is FALSE. Repair is a stated hypothesis (a
   `Circ.callsIdM` guard, in kind with `hasCall`/`noCall`), not a tactic. Blocks `CallInv` and
   `Gidney2025/Program/Inline`.
2. **Adequacy of the control compile is unproved** — no theorem says `Com.control? c C` *means* the
   controlled channel of `C`. It is load-bearing for `ExD`'s basis-action bridge, which is why
   `ExD_CtrlEmbedIte` is red. Restricting that bridge to the control-free fragment is a **spec
   change** — bring it to the owner, do not do it silently.
3. **The two analyses disagree about one term.** `cost_is_not_total_on_lowerable` (proved): a
   controlled Hadamard has a denotation and no cost. Policy call — it moves published numbers.
4. **`GE2021QCLA`'s cost pins are stale** and were already recorded stale on 2026-08-12
   (`GE2021Paper.lean:2032`). Do **not** re-pin numbers you cannot attribute.
5. `FormalRV.QParamSpec.MeasAdder` is red on four pins that moved with the authorised program correction;
   one of them still expects the pre-repair `CX(2,2)` self-loop.

## AFTER DJ

Goal 3 wants all five. The other four are **thin wrappers over frozen library gadgets** —
`measAdder` is literally one call, `lookup` is `X ; call unaryQROM` with `unaryQROM` recursing on
address width, `grover` calls `groverOracle → mcz → andChain`, `shor` calls the modexp stage. Their
structural obligations are proofs about the LIBRARY, not about the exercise. The shared prerequisite
nobody has built is: characterise those gadgets' elaborates once, the way the domain algebra did for
the constructors. Do that before attacking the four lanes individually.

⚠ Re-scope the survey's `H^{⊗n}` warning to **Grover only** — its diffusion genuinely acts on a
superposition. Lookup is probably kickback-structured like DJ; check before assuming.

## HOW TO WORK

* **Steady progress.** Land one obligation at a time, verify it, move on. Do not open a second
  front before the first is green. No `sorry`, ever — if something will not close, revert it and say
  so rather than leave it in the file.
* One canonical path: `Circ --elabAt--> ground Circ --toBaseCom--> BaseCom --c_eval-->`, with
  RESOURCE independent via `pevalAt --> costSym`. Never add a semantics, an evaluator or a spec
  system; merge into the canonical one. Keep `python scripts/check_semantics_rails.py` green.
* Do not use the word "rail". One semantics, and specifications to prove. Two evaluators disagreeing
  is a defect to close.
* Prove parametrically. `#guard` at small scale is a sanity check, never the claim. No `decide` /
  `native_decide` in theorems.
* The spec norm is binding: W → S → A → R → N, every line present. If a line turns out unprovable
  that is a spec change that comes back to the owner — never silently prove something weaker.
* Report the exit code and the wall clock. A finding is worth more than a green build.
