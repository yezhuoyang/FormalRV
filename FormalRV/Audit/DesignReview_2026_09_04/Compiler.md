# OCaml compiler design review — 2026-09-04

This is a review of the working files in `C:/Users/yezhu/Documents/FormalRV/compiler`, not a clean Git revision. The repository contains extensive pre-existing changes. No compiler or Lean source was edited for this review. File references below use the outer `C:/Users/yezhu/Documents/FormalRV` directory as their root; thus `compiler/lib/progc.ml` and `FormalRV/Audit/...` are sibling paths. Line numbers refer to the files inspected during this review.

## Assessment

The compiler is doing three jobs that need different contracts: produce candidate programs quickly, calculate resource bounds, and provide evidence that the candidates preserve the source. These jobs are currently interleaved in handwritten mirrors of the Lean implementation, special cases for the Shor examples, printers with semantic responsibilities, and diagnostic checkers. As a result, “compiled”, “the output equals the golden file”, “the checks passed at a witness”, and “the program is correct for all admissible parameters” can easily be confused.

The existing negative controls and honest discussion of limitations are valuable. The problem is that much of this discipline lives in comments and ad hoc commands instead of interfaces and machine-enforced gates. The primary recommendation is to make the OCaml implementation an explicitly untrusted candidate producer and give each pass a small, independently checked contract. Freeze the meanings of the existing languages while changing the implementation and verification interfaces around them.

## Checks actually run

- Rebuilt successfully with `dune build` after prepending `C:/Users/yezhu/AppData/Local/opam/4.14.1/bin` to `PATH`. The default PATH finds Dune from the Coq installation but does not find this OCaml compiler.
- Ran `compiler/_build/default/bin/main.exe progc --check` from the outer repository root: **22 byte-identical, 0 differ, 0 refused**. This checks the current compiler against current files, not an independent implementation.
- Ran `main.exe selftest`: all currently printed negative/positive controls passed; code well-formedness printed `wf=ok` for Surface, Steane, LP2, LPProc, and LP20.
- Ran `progc --check 90_Pauli 50_Shor does_not_exist`: printed **2 byte-identical, 0 differ, 1 refused**, with **process exit code 0**.
- Loaded the rebuilt `formalrv_compile.cma` in OCaml 4.14.1 through standard input. In-memory probes below exercised real library functions, not rewritten approximations. They created no fixtures or source edits.

No complete Lean/OCaml semantic equivalence check, full QEC/system verification, or fault-tolerance proof was performed here. The previous compilation audits contain important additional physical and semantic findings; they are not superseded by a successful build or golden comparison.

## New or independently confirmed findings

### C01 — P1: resource computation depends on declaration order and silently truncates an acyclic call chain

**Confirmed.** `compiler/lib/progc.ml:338–352` runs `memo_pass` at most eight times, although the comment calls this a fixpoint. `compiler/lib/ppmc.ml:479–483` returns `zero_counts` for an absent callee or argument-count mismatch. Every gadget gets a memo entry even if that entry was computed from unresolved children, so membership does not establish completeness.

Reproduction: construct ten zero-argument gadgets `g0 -> g1 -> ... -> g9`, with `g9` performing one measurement. `build_memo` plus `counts_with` reports:

```text
depth10_g0_meas=0 reverse_declaration_meas=1 recursive=0
```

Changing only declaration order changes the measured resource result. `assemble` subsequently labels this acyclic program `exact` (`progc.ml:410–414`). The same zero fallback is the root of the previously reported reversed-call undercount; this probe is an additional, entirely acyclic failure mechanism.

**Fix:** resolve names and check arities before lowering. Compute strongly connected components once. Evaluate acyclic components in topological order, and give recursive components an explicit recurrence or an unsupported result. Resource lookup must return `Known`/`Unresolved`/`Invalid`, never zero on failure. A user-configurable fuel limit must not change a result called exact.

**Acceptance check:** counts are invariant under all declaration permutations; a chain substantially longer than eight evaluates correctly; unknown names and wrong arities fail by name. Exercise a real recursive component separately.

### C02 — P1: OCaml machine integers violate the declared natural-number semantics, including wire equality

**Confirmed.** `compiler/lib/gexpr.ml:18–29,96–129` and `compiler/lib/prog.ml:151–178,205–225` represent and calculate natural-number expressions with OCaml `int`. Addition, multiplication, and exponentiation overflow without a refusal. This is not confined to diagnostic counting: `compiler/lib/ppmc.ml:82–85` uses `eval0` to decide whether two closed indices are the same wire, feeding the Pauli/Clifford optimizer.

Actual results on the installed 64-bit OCaml:

```text
Prog.eval0 (2^62) = -4611686018427387904
Prog.eval0 (2^63) = 0
Prog.fold_e (4611686018427387903 * 2) = -2
Ppmc.same_wire_d [] (Z at 2^63) (Z at 0) = Some true
```

This contradicts the stated `Nat` semantics. It can affect optimization decisions and can turn resource widths or loop bounds into zero or negative values. The probe uses deliberately large values to isolate the defect; it does not assert that a particular shipped Shor instance reaches this exact overflow.

**Fix:** use arbitrary-precision nonnegative integers for semantic expressions and checked conversions at finite-memory execution boundaries. Keep bounded implementation counters as a separate type. If arbitrary precision is deferred, overflow must produce an explicit error and never participate in a successful semantic decision.

**Acceptance check:** compare expression evaluation and wire equality against Lean `Nat` for values around `2^62`, `2^63`, and RSA-sized arithmetic, together with ordinary small values.

### C03 — P1: a generic control pass silently assumes the Shor program's names and workspace layout

**Confirmed.** `compiler/lib/ctrl_elim.ml:48–60` chooses work wires using `bits`, `m`, and a special case for the literal gadget name `modMulInPlace`. `descend` is applied to every compiled unit (`compiler/lib/progc.ml:479–482`); it is not restricted to a checked Shor profile. The transformed program retains its original width (`ctrl_elim.ml:295–297`).

The ordinary parsed source

```text
program[q: 4, c: 0]:
  ctrl 0:
    CCX(1, 2, 3)
```

passes through `Prog.parse_file`, `Ctrl_elim.descend`, and `Ppmc.to_ppm`, and produces measurements/frames on **`q[m+4·bits+7]`**. Its parameter list is empty and its quantum width remains **4**. The pass introduced undeclared parameters and an unallocated data wire instead of rejecting an unsupported allocation. A different source with parameters named `m` and `bits` can also satisfy parsing while violating the hard-coded freshness assumption.

**Fix:** parameterize control elimination by an explicit workspace assignment with freshness, nonaliasing, placement, width, and clean-ancilla obligations. Put the existing Shor assignment in the Shor project manifest or checked example adapter. The generic pass should either derive a valid assignment or return the missing obligation. Do not dispatch semantic behavior by user gadget name.

**Acceptance check:** the four-wire example gets a valid declared scratch allocation or a precise rejection; unrelated gadget renaming does not change allocation; deliberately overlapping assignments fail the checker.

### C04 — P1: diagnostics are not build gates, and artifacts may be written before failure is established

**Confirmed.** `compiler/bin/main.ml:299` writes `.qec` before R2 runs. R2 can then refuse at lines 311–313. At lines 351–359, the SSA, schedule, request, and declaration check results are computed; lines 383–388 write `.sysprog` and return `Program`/`Library` irrespective of their booleans. `report_one` prints the failures (`393–434`). The `lower` command installs outputs whenever the outcome is `Program` or `Library` (`598–652`), with no combined correctness gate.

`progc --check ... does_not_exist` demonstrably returns exit code **0** despite a refusal. `progc --check` only prints the final counters (`759–760`). Likewise the negative controls return diagnostic strings rather than assertion results (`ssa_check.ml:711–737,1409–1431`); `selftest` prints them (`main.ml:438–442`). A future “BROKEN CHECKER” would therefore still be a successfully exited process.

**Fix:** introduce a structured result with explicit statuses, such as candidate-produced, validation-failed, validation-incomplete, and accepted. Define the required checks in one place. Return nonzero on a failed acceptance command. Stage all outputs and install them together only after the applicable gate succeeds. Preserve diagnostic artifacts under an explicit diagnostic command, not by silently treating them as accepted outputs.

**Acceptance check:** inject one failure for each check, an unsupported R2 construct, a golden mismatch, and a missing input; each acceptance command must fail without partially replacing the artifact set. A deliberately broken selftest assertion must fail Dune/CI.

### C05 — P2: malformed code declarations can silently select the default code distance

**Confirmed.** `compiler/lib/qppm_parse.ml:579–590` recognizes a `d=` token but falls back to `(name,3)` for other trailing tokens; additional tokens are also ignored.

```text
code surface distance=9
```

parses successfully as `surface, d=3`. This makes a plausible spelling error change the physical code and every derived resource number. It is particularly inconsistent with the strict unknown-key handling of `Machine_decl.parse_line`.

**Fix:** share one strict, typed code-declaration reader across the front ends. Require the complete token sequence to be consumed, reject unknown/duplicate fields, and report the original line/span. Do not infer default values after recognizing a malformed field.

**Acceptance check:** `d=9` succeeds with 9; `distance=9`, `dd=9`, duplicate distances, trailing junk, non-integers, and unsupported distances fail explicitly.

### C06 — P2: multiple entry points are silently discarded, differently in the two front ends

**Confirmed.** The `.prog` parser accumulates programs (`compiler/lib/prog.ml:975–998`), but `compile_unit` selects only `d :: _` (`compiler/lib/progc.ml:486–488`). The `.qppm` reader instead overwrites `prog_body` at each program block (`compiler/lib/qppm_parse.ml:688–713`).

An in-memory `.qppm` with an X-frame program followed by a Z-frame program parses and retains **only the Z frame**. Thus the front end silently chooses first or last depending on layer.

**Fix:** decide whether a file contains exactly one entry point or a collection requiring explicit selection. Enforce that in the AST, parser, and CLI. Similarly reject duplicate gadget names and duplicate formals before any association-list lookup selects an arbitrary declaration.

**Acceptance check:** a two-program file has a documented, explicit result; no source unit vanishes from compilation because of list-head selection or record overwrite.

### C07 — P2: the two expression evaluators disagree on division by zero

**Confirmed, fail-closed at the target evaluation boundary.** `Prog.eval_e` implements `Nat` division/remainder (`compiler/lib/prog.ml:149–159`), while `Gexpr.idx_eval` raises for zero divisors (`compiler/lib/gexpr.ml:121–126`). `of_gexpr` translates the same expression into the target syntax.

```text
Prog.eval0 (5 / 0) = 0
Gexpr.idx_eval env (Gexpr.of_gexpr (5 / 0)) = Failure "index division by zero"
```

This is a compiler-domain mismatch, not evidence that the target checker silently accepts a wrong quotient. It matters because a generic statement that this translation preserves evaluation needs an explicit nonzero-divisor assumption or matching total semantics.

**Fix:** either preserve natural-number total semantics consistently, or make nonzero divisors part of elaboration and of the translation theorem's domain. Surface the restriction before emitting the target.

**Acceptance check:** a commuting evaluation diagram over all supported operators, with zero-divisor controls that establish the chosen policy.

### C08 — P2: “capture-free” substitution implements shadowing but does not prevent capture

**Confirmed for the public expression API; full shipped-artifact reachability not established.** `compiler/lib/prog.ml:195–200` removes the binder's name from the substitution domain but does not rename the binder if it occurs free in a substitution image.

```text
subst_e [x := rv_i] (Σ rv_i < 2 . x)
    = Σ rv_i < 2 . rv_i
```

With external `rv_i=7`, the intended value is 14; the returned expression evaluates to **1**. The comment equates binder shadowing with capture avoidance, which is mathematically incomplete.

`ppmc.ml:504–517` relies on reserving `rv_` names as a workaround. However, the `.prog` parameter parser accepts `params rv_i` (`prog.ml:951–956`, confirmed by probe), and `.qppm` parameter/formal lists are also plain strings (`qppm_parse.ml:656–682`). Its index-atom reader checks the prefix only when reading an expression. The invariant is therefore not represented by the types and is not enforced uniformly at binders.

**Fix:** represent binder identity separately from user spelling, or implement genuine alpha-renaming with free-variable analysis. Enforce reserved names at every source declaration boundary if reserved strings remain. Give substitution its own preservation law instead of relying on naming comments in callers.

**Acceptance check:** standard capture, shadowing, nested-binder, and substitution-composition examples; generated names remain fresh when source binders are repeated or use reserved spellings.

### C09 — P2: diagnostic exception handling is inconsistent across passes

**Confirmed by inspection.** `compiler/lib/ctrl_elim.ml:275–303` raises its own `Refuse`, while the `progc` driver catches only `Prog.Perr` and `Ppmc.Refuse` (`compiler/bin/main.ml:673–675`). Some numeric parse sites use `int_of_string` directly (`qppm_parse.ml:586,603`), outside the named parse errors caught by `run_one`. An unsupported pass input can therefore terminate a corpus run instead of producing the advertised per-file refusal.

**Fix:** use one public diagnostic/result type with source spans and pass context, converting implementation exceptions at module boundaries. Test every documented unsupported constructor and malformed numeric field through the CLI.

## Existing findings that remain architecturally relevant

### C10 — P1: bound direction is not carried by resource computations

**Already reported in `FormalRV/Audit/CompilationReviewRound2/Review.md:86–92`; independently reconfirmed.** `compiler/lib/ppmc.ml:460–461` sums the two branches as a ceiling. `progc.ml:410–414` chooses `exact` from absence of recursion. A probe with `if 0 = 0` and one measurement in each branch emits `resource { meas: 2, ..., bound: exact }`, although the executed branch performs one measurement.

The loop counter also deliberately computes ceilings (`ppmc.ml:486–524`). Conversely, unresolved recursive call contributions begin at zero. These quantities cannot share a single unqualified `counts` type and acquire a reliable direction tag at final printing.

**Fix:** attach exact/upper/lower/unknown evidence to each resource component as it is constructed. Make sequential, conditional, loop, and recursive composition state which directions they preserve. Do not assume a truncated recurrence remains a lower bound after applying upper-bound branch/loop rules.

### C11 — P1: reversed and unresolved calls can contribute zero resources

**Already reported in `FormalRV/Audit/CompilationReviewRound2/Review.md:76–84`; implementation still contains the root.** `compiler/lib/ppmc.ml:479–483` performs a raw name lookup, whereas inversion is encoded by `!rev!` in `compiler/lib/prog.ml:336–343`. No match returns zero. An independent `counts_with [] (Call("missing",[],MapId))` probe returns measurement count **0**.

This should be repaired together with C01 by typed call resolution, not by adding another prefix special case to each consumer. A resolved call should carry callee identity, direction/control mode, arity, and placement once.

### C12 — P1: recursive resource layout is inferred from a shape guess rather than a checked recurrence

**Already reported in `FormalRV/Audit/CompilationReviewRound2/Review.md:44–52`; current root confirmed by inspection.** `compiler/lib/rules1.ml:1159–1176` lowers a recursive call against a zero-width self stub, then scales local cursor totals by a depth parameter (`1196–1214`). This assumes a particular recurrence. It does not by itself establish correct per-child bases for branching recursion, or account for a nonzero base case.

**Fix:** carry a recursive resource/layout certificate with the call component: recurrence, base case, child multiplicity, and disjoint child offsets. If no such certificate exists, return an unsupported recurrence instead of a guessed width. Reuse the previous audit's recursive lookup witness as a permanent regression.

### C13 — P1: same-output tests are being asked to stand in for cross-language agreement

**Already documented prominently in `compiler/README.md:42–50` and `FormalRV/Audit/ExamplePipelineReview_2026_09_04/FIXES.md`.** All 22 golden comparisons pass now. This demonstrates deterministic reproduction of the current golden files, not correctness relative to Lean, the source, or the physical implementation.

The README also calls byte identity the only meaningful acceptance criterion (`52–60`), and `main.ml:658–663` still describes comparison with the Lean emitter. The disk artifact can have been generated by the same OCaml code. The printed diff even labels the disk side `lean` (`main.ml:753–754`) without establishing its producer.

The write-side “round trip” checks parser success and gadget count (`main.ml:693–705`), not AST equality or full spec preservation. A printer dropping or rewriting a statement can preserve both. The source comment itself acknowledges this gap (`685–692`).

**Fix:** keep goldens as formatting regression tests, with honest labels. Separately check `parse(render(ast)) = ast`, source/spec provenance hashes, and pass certificates against an independently specified semantics. Equality of comments/spacing is stricter than semantic necessity; equality of gadget count is much weaker than semantic necessity. Neither should define the trust boundary.

## Design debt that makes agent contributions inconsistent

### C14 — P2: language and pass contracts are duplicated as unrestricted OCaml modules

The library has **18 `.ml` modules, 13,251 lines, and no `.mli` interfaces**. Large components include `rules2.ml` (2,563 lines), `ssa_check.ml` (1,888), `rules1.ml` (1,435), `sys_ast.ml` (1,169), and `prog.ml` (1,046). `Prog` and `Qppm_parse` each implement trimming, splitting, precedence parsing, identifiers, and expressions. `Prog.extremes_e` and `Gexpr.extremes` duplicate bounds reasoning across almost-identical expression languages. Parallel QEC/system walkers derive footprints, totals, free variables, and renderings, with subtly different treatment of call bases and loop binders.

The issue is not that every line must be shared. It is that phases and invariants are not enforced: the same unrestricted string/AST can be unresolved, rebased, compiler-generated, or ready to render. `resolveRecArgs` is explicitly non-idempotent (`prog.ml:1027–1033`) but receives and returns the same `prog_file` type, so applying it twice is type-correct.

**Fix:** add narrow `.mli` interfaces and phase types (`Parsed`, `Resolved`, `Placed`, `Lowered`) before reorganizing folders. Centralize symbol identity, source locations, expression arithmetic, binder traversal, and declaration parsing. Keep language-specific constructors explicit. A phase transition should expose its preconditions/postconditions and a single owner module.

### C15 — P2: validation walks need one shared expansion semantics, with check-specific analyses

`ssa_check.ml` separately traverses programs for bands, allocated ancillas, classical bits, requests, declarations, and timing. Comments about aborted/empty walks recur near lines 663, 916, 1371, and 1616. That repeated repair history is evidence of multiple consumers having to rediscover call binding, offsets, loop grounding, and missing witness behavior.

`check_schedule` specifically skips calls and scans loop bodies once (`ssa_check.ml:1003–1014`), checks only syntactically equal two-qubit sites (`1021–1027`), and compares timestamps only when they fold to literals (`1029–1036`). This is useful local validation, but the name and green status can be read more broadly than the implementation warrants.

**Fix:** define one finite instantiated event stream with well-defined scoping, call offsets, witness validation, fuel/size limits, and an explicit incomplete result. Run independent set/order analyses over it. Retain structural parametric checks as a distinct API. Label the timing check as local monotonicity unless it also establishes expanded-call order, operation durations, and resource exclusivity.

### C16 — P2: machine/spec metadata is repeatedly parsed out of raw text

`Qppm_parse.parse_file` validates the machine/spec headers but deliberately does not store them in `qppm_file` (`qppm_parse.ml:609–654`). `run_one` then reopens and reparses the same source for machine and spec (`main.ml:249,268`). The rationale in the comment is that hardware does not belong in the program algebra.

That separation is correct, but a document-level record can hold `{ program; declarations; obligations; provenance }` without putting hardware into the circuit AST. Reading the same bytes multiple ways creates inconsistent strictness, duplicate errors, and opportunities for metadata loss. `main.ml:58–195,617–623` additionally extracts and splices authored regions from a destination file during regeneration, creating a second metadata source.

**Fix:** parse the document once; keep circuit syntax and compilation context as separate typed fields. Move user-authored downstream obligations to an explicit sidecar or manifest, or make the source-of-truth policy an explicit part of document loading. Regeneration should merge typed structures and reject duplicate ownership, not splice potentially conflicting text blocks.

### C17 — P2: examples and Shor-specific policy are embedded in the generic driver

`compiler/lib/progc.ml:108–179` duplicates source/destination/corpus knowledge described as matching Lean `SourceSpecs`. Adding an example requires changing compiler code. Several source files live under `Arithmetic` or `Audit` while their outputs live under `Examples`; many special cases encode those locations. `compile_unit` takes an example name rather than a source path plus an explicit entry point. `ctrl_elim.ml` independently embeds Shor-specific names and placements.

**Fix:** make the generic CLI consume a path or compilation-unit manifest. Put examples, entry points, code choice, witness sets, expected status, and outputs in one machine-readable project manifest. Both Lean and OCaml should consume that manifest. Keep canonical source provenance separate from derived file placement.

### C18 — P2: the test command and toolchain are not reproducible acceptance infrastructure

Only `lib/dune` and `bin/dune` define build stanzas; there are no Dune test stanzas in the compiler tree. The binary's `selftest` is a manually invoked report, and its strings do not fail the process. `bin/dune:3` disables all warnings; `lib/dune:3` makes warnings nonfatal. Future missing match arms or unused stale code therefore need not break the build.

`ocamlenv.sh:5–8` hard-codes this user's installation path and switch. The compiler has no `.opam` package/lock or local switch declaration. `dune-project` specifies a Dune language version but not the OCaml toolchain. This makes a fresh agent or another reviewer start by rediscovering one developer's machine.

**Fix:** provide a reproducible toolchain definition, an ordinary `dune runtest` target, and CI that invokes it with nonzero failure propagation. Require exhaustiveness/redundancy warnings for semantic modules; do not disable the entire executable's warning set. Keep a minimal documented environment bootstrap that is independent of the username.

### C19 — P2: historical prose inside active code has become an unreliable specification

Examples of contradictory current guidance:

- `compiler/README.md:68–74` says Shor is refused and to use the Lean emitter; the rebuilt compiler now accepts both Shor units and matches their current files.
- `compiler/lib/gexpr.ml:1–12` describes a six-arm target with division/modulo refused, while lines 96–108 define target division/modulo/array constructors.
- `compiler/lib/qppm_ast.ml:49` says only identity placement has a QEC image, while later implementation work handles shifts.
- Negative-control comments say “asserts” while the implementation formats strings (C04).
- The same comments explain former bugs, current contracts, paper-specific policy, user quotations from prior tasks, and temporary limitations. An agent searching by keyword cannot easily distinguish these categories.

**Fix:** keep active source comments short: current invariant, why it matters, and the theorem/test that enforces it. Move historical diagnosis to dated issue/decision records with status, owner, and replacement links. Generate capability and corpus-status tables from actual checks. Do not leave obsolete imperative advice beside the active implementation.

## Suggested order of work

1. Turn existing acceptance commands into real gates and preserve the previous audits' failing examples. This makes subsequent refactoring reviewable.
2. Fix zero-on-missing resource lookup, unchecked integer arithmetic, and generic control allocation. These change emitted meaning or claims.
3. Add one strict elaboration boundary for names, arities, entry points, generated-name freshness, natural-number domains, and metadata. Preserve source spans.
4. Introduce phase types and a single call/binder/layout contract. Share only the traversal/arithmetic mechanisms whose semantics are genuinely the same.
5. Add per-pass translation validation and provenance. Treat an emitted artifact as a candidate until its applicable evidence is checked; publish an evidence record next to it.
6. Replace duplicated example tables with a manifest, then move folders and retire superseded documentation. Folder moves before ownership/interfaces stabilize will generate more drift.

An especially useful acceptance bundle for a human reviewer would state: the exact source hash and entry point; compiler/pass versions; source and target AST hashes; code and machine declarations; exact/upper/lower status of each resource claim; which obligations were kernel-checked; which checks were finite tests and at which admissible witnesses; and any explicitly unresolved claims. That bundle can be compact and generated. It should replace the need to infer trust from dozens of green console lines and historical comments.

## Reproducing the main in-memory probes

After building, start OCaml from `compiler/` and paste the following. These commands do not modify the repository. They exercise the actual built library. The load paths assume Dune's current ordinary bytecode layout.

```ocaml
#directory "_build/default/lib/.formalrv_compile.objs/byte";;
#directory "_build/default/lib";;
#load "formalrv_compile.cma";;
open Formalrv_compile;;
open Gexpr;;
open Qppm_ast;;

let gs = List.init 10 (fun i ->
  { Progc.qname = "g" ^ string_of_int i;
    qparams = [];
    qbody = if i = 9 then Meas (GLit 0, GLit 0)
            else Call ("g" ^ string_of_int (i + 1), [], MapId) });;
let count gs = Prog.pretty
  (Ppmc.counts_with (Progc.build_memo gs) (Call ("g0", [], MapId))).meas;;
count gs;;             (* "0" *)
count (List.rev gs);;  (* "1" *)
Progc.recursive_gadgets gs;;  (* [] *)

Prog.eval0 (GPow (GLit 2, GLit 63));;  (* 0 *)
Prog.fold_e (GMul (GLit max_int, GLit 2));;  (* GLit (-2) *)
Ppmc.same_wire_d []
  (Ppmc.zq (GPow (GLit 2, GLit 63))) (Ppmc.zq (GLit 0));; (* Some true *)

let f = Prog.parse_file
  "program[q: 4, c: 0]:\n  ctrl 0:\n    CCX(1, 2, 3)\n"
  |> Ctrl_elim.descend;;
let d = List.hd f.Prog.fprograms;;
f.Prog.fparams;;  (* [] *)
d.Prog.pqubits;;  (* GLit 4 *)
(* The rendered output contains q[m+4·bits+7]. *)
Ppmc.render_body 2 (Ppmc.to_ppm d.Prog.pbody);;

(Qppm_parse.parse_file
  "code surface distance=9\nprogram[q: 1, c: 0]:\n  frame X q[0]\n")
  .Qppm_ast.code_decl;;  (* Some ("surface", 3) *)

let captured = Prog.subst_e [("x", GVar "rv_i")]
  (GSum ("rv_i", GLit 2, GVar "x"));;
Prog.eval_e [("rv_i", 7)] captured;; (* 1, whereas capture avoidance gives 14 *)
```
