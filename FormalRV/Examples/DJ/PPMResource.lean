/-
  FormalRV.Examples.DJ.PPMResource
  ───────────────────────────────────
  **`DJLegacy.qppm`'s SPEC, PROVED AS FAR AS THE ARTIFACT STATES ONE — and the answer to "can you
  fully prove it?" is NO, for two independent reasons, NEITHER of which is that the proof is hard.**

  ## ⚠⚠⚠ (1) THE SEMANTIC COLUMNS DO NOT EXIST

  `FormalRV/Examples/DJ/DJLegacy.prog` — the source `DJLegacy.qppm` is compiled from — carries **no `spec`
  block at all**.  So the emitter derived a `resource` line and nothing else, and the artifact's
  two spec blocks read, in full:

      spec djOracle:
        resource   { meas: n·6, frame: n·8, magicT: 0, synthEps: 0 }
      spec program:
        resource   { meas: n·6+(6+n·6+(n·6+n)), frame: …, magicT: 0, synthEps: 0, bound: upper }

  ⇒ **`qppm_spec_def` REFUSES this file** — *"spec `program`: no `requires` line"*.  There is no
  `assumes`, no `ensures`, no `outcomes`.  `ppmSpecSat` cannot be STATED from it, so "prove
  `DJLegacy`'s spec" is a COUNTING obligation, not a quantum-semantics one, and the rotation-gadget
  machinery a semantic claim would need is not what this file asks for.  §3 pins the absence.

  ⚠ ITS SIBLING IS A DIFFERENT FILE.  `DJ.qppm` — the same circuit, compiled from
  `FormalRV/Examples/DJ/DJ.prog` — DOES carry `requires`/`assumes`/`ensures`/
  `outcomes`.  `ex_*` and `NN_*` are two lineages with two sources; `DJLegacy.qppm` is not built from
  `DJ.prog` and never was.

  ## ⚠⚠⚠ (2) THE RESOURCE COLUMN IS NOT KERNEL-CHECKABLE

  `specPPMCostOK`/`specPPMCostLE` route through `lowerAt` → `QParamPPMAST.eventsIn`, whose recursion
  the KERNEL will not reduce: `decide` and `rfl` both fail on expressions `#eval` answers instantly.
  ⚠ `native_decide` would close them and is NOT used — this tree bans it, and a `native_decide` on
  a resource claim is the worst place to spend that trust.

  ★ SO §2 IS `#guard`, WHICH THE COMPILER RUNS AT BUILD TIME.  That is weaker than a kernel theorem
  and stronger than the prose table its predecessor shipped; the distinction is stated rather than
  blurred.  ◻ OWED: a kernel-reducible `lowerAt`, or an arithmetic proof of `countMeas` over the
  loop.

  ## ⚠⚠⚠⚠ THE PREDECESSOR REACHED THE WRONG VERDICT, AND ITS OWN MARGIN SAYS WHY

  `PPM/Proofs/ExDJResource.lean` (deleted by `fc401acd`) was headed **"`DJLegacy.qppm`'s PROGRAM
  RESOURCE LINE IS FALSE FOR `n ≥ 2` — machine-checked"**, on this table:

      n = 1 :  declared 25   counted 25    ✓        n = 3 :  declared 63   counted 51    ✗
      n = 2 :  declared 44   counted 38    ✗        n = 4 :  declared 82   counted 64    ✗

  ★★ **THE COUNTED COLUMN IS NOT A FUNCTION OF `n`.**  `DJLegacy`'s oracle is
  `for i < n: if (a >> i) % 2 = 1: CX(i, n)`, so the ground count depends on `a` — and that table
  was taken along a line of FIXED `a` (popcount 1) and read as a law in `n`.  Re-measured at eleven
  points with BOTH parameters varied, the law is

      ground meas  =  declared meas  −  6 · (n − popcount(a below n))

  — six per CLEAR bit, one skipped `CX`, three π/4 rotations at two joint measurements each.  So
  `n = 3` counts **57** at `a = 5` and **63** at `a = 7`; **no `a` gives 51**.  And at
  `a = 2^n − 1` the declared figure is EXACTLY ATTAINED at every `n` tried.

  ⇒ **THE DECLARED FIGURE IS A CEILING AND IS CORRECT AS ONE.**  What was wrong is the RELATION:
  `specPPMCostOK` demands `declared == actual`, while the emitter derives the key with
  `countsWith`, whose `.ite` arm is `x + y` — documented THERE as a deliberate resource ceiling,
  because which arm survives depends on the parameter point and an allocator that under-counts
  hands out a wire twice.  The fault was never in the artifact.

  ⚠ THIRD OCCURRENCE OF THIS TRAP.  `PauliCond`'s margin records it for `clifford`,
  `PauliCall` fell into it a second time, and the deleted file — whose own docstring says *"fit
  at ≥3 points, and never at a symmetric one"* — then fit four points along a line that held the
  branch parameter fixed.  **A ceiling over a compile-time branch cannot be fitted by varying only
  the loop bound.**
-/
import FormalRV.QParamSpecPPM.Surface.Spec
import FormalRV.QParamSpecPPM.Surface.FromQppm
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.DJ.PPMResource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM

/-! ## §1 THE BINDING — the parse of the shipped artifact, not a transcription -/

qppm_file_def exDJ from "FormalRV/Examples/DJ/DJLegacy.qppm"

/-- A parameter point.  ⚠ `rec` is the record BASE; it moves the record band and must not move the
measurement count, which §2 exercises by varying it. -/
def pt (n a rec : Nat) : VarEnv := [("n", n), ("a", a), ("rec", rec)]

/-! ## §2 ★★★★ THE RESOURCE BOUND — COMPILER-CHECKED, at eleven points, BOTH parameters varied

⚠⚠ `#guard`, NOT `theorem`.  See the header: `lowerAt` goes through `eventsIn`, whose recursion the
kernel will not reduce, so `decide`/`rfl` fail here while `#eval` answers instantly.  These DO run
at build time — a `#guard` that fails is a build error — so they are a gate, just not a kernel one.

⚠ THE POINTS ARE CHOSEN AGAINST THE PREDECESSOR'S MISTAKE: three values of `n`, and for each an
`a` from all-clear to all-set, plus two values of `rec`.  A table along fixed `a` is exactly what
produced "the line is FALSE". -/

-- ★ the bound HOLDS, everywhere
#guard specPPMCostLE exDJ (pt 1 0 1) 64
#guard specPPMCostLE exDJ (pt 1 1 1) 64
#guard specPPMCostLE exDJ (pt 2 0 1) 64
#guard specPPMCostLE exDJ (pt 2 1 1) 64
#guard specPPMCostLE exDJ (pt 2 2 1) 64
#guard specPPMCostLE exDJ (pt 2 3 1) 64
#guard specPPMCostLE exDJ (pt 2 3 2) 64
#guard specPPMCostLE exDJ (pt 3 0 1) 64
#guard specPPMCostLE exDJ (pt 3 5 1) 64
#guard specPPMCostLE exDJ (pt 3 7 1) 64
#guard specPPMCostLE exDJ (pt 3 7 2) 64

/-! ### §2a ⚠⚠ THE BOUND IS TIGHT — the anti-vacuity `≤` cannot do without

`≤` alone is satisfied by declaring any large number, so an inequality with no attainment witness
is evidence of nothing.  ★ The ceiling is ATTAINED exactly when every bit of `a` below `n` is set:
the compile-time branch fires on every trip and no `CX` is skipped. -/

#guard (costOf (lowerAt exDJ (pt 1 1 1) 64)).meas == 25
#guard (costOf (lowerAt exDJ (pt 2 3 1) 64)).meas == 44
#guard (costOf (lowerAt exDJ (pt 3 7 1) 64)).meas == 63
#guard declaredAt exDJ (pt 1 1 1) "meas" == some 25
#guard declaredAt exDJ (pt 2 3 1) "meas" == some 44
#guard declaredAt exDJ (pt 3 7 1) "meas" == some 63

/-! ### §2b ⚠⚠⚠ AND THE `==` READING IS REFUTED — so the change of relation is not cosmetic

If `specPPMCostOK` and `specPPMCostLE` agreed here the weakening would buy nothing.  At
`n = 2, a = 1` one bit of `a` is clear, one `CX` is skipped, and the count falls 6 below. -/

#guard !(specPPMCostOK exDJ (pt 2 1 1) 64)
#guard (costOf (lowerAt exDJ (pt 2 1 1) 64)).meas == 38
#guard (costOf (lowerAt exDJ (pt 3 5 1) 64)).meas == 57

/-! ⚠⚠ **THE PREDECESSOR'S `n = 3` FIGURE, REFUTED.**  It recorded `counted 51`; the ground count
is `45` at `a = 0`, `57` at `a = 5` and `63` at `a = 7`, and **no `a` gives 51**.
⚠ A `/-- … -/` DOCSTRING CANNOT PRECEDE A `#guard` — a doc comment attaches to a DECLARATION and
`#guard` is a command, so this is a section comment. -/
#guard (costOf (lowerAt exDJ (pt 3 0 1) 64)).meas == 45
#guard (costOf (lowerAt exDJ (pt 3 5 1) 64)).meas != 51
#guard (costOf (lowerAt exDJ (pt 3 7 1) 64)).meas != 51
#guard (costOf (lowerAt exDJ (pt 3 0 1) 64)).meas != 51

/-! ### §2c ★ THE LOWERING DROPS NOTHING

⚠ WITHOUT THIS THE BOUND IS ABOUT A SHORTER PROGRAM.  `refusalsAt` counts events the ground rail
refused, un-inlined calls, and Clifford frames it cannot represent; a nonzero value would mean the
ground side is not the whole program and `≤` would hold for the wrong reason. -/

#guard refusalsAt exDJ (pt 1 1 1) == 0
#guard refusalsAt exDJ (pt 2 3 1) == 0
#guard refusalsAt exDJ (pt 3 7 1) == 0
#guard refusalsAt exDJ (pt 3 0 1) == 0

/-! ### §2d ★ `magicT: 0` IS THE TRUTH HERE, not an artefact of a weak counter

⚠ `Spec.lean`'s header records that `magicT` UNDER-counts in general (a depth-≥4 rotation consumes
further magic with no `.useT`).  For `DJLegacy` it is nevertheless a real claim: the program is
CLIFFORD — every rotation is π/2 or π/4 — so zero is the fact. -/

#guard (costOf (lowerAt exDJ (pt 3 7 1) 64)).magicT == 0
#guard (costOf (lowerAt exDJ (pt 3 7 1) 64)).magicCCZ == 0

/-! ## §3 ★★★★ WHAT IS KERNEL-CHECKED — and it is the answer to the QUESTION

The cost side above is compiler-checked.  What follows is proved in the kernel, and it is the part
that settles "can you fully prove this spec": **the semantic columns are not there to prove.**
Since P8 v3 (2026-10-03) each block also carries `ensures unspecified within 2 * (L_u)`: an error
bound with no state to bound the distance to. -/

/-- ★★★ **THE `program` SPEC BLOCK IS `ensures unspecified` WITH ITS ERROR BOUND, THEN ONE
`resource` LINE, AND NOTHING ELSE.**

⚠ THIS IS THE WHOLE OBLIGATION THE ARTIFACT CARRIES.  No `requires`, no `assumes`, no `outcomes`,
and the only `ensures` is `unspecified` (P8 v3, 2026-10-03: a unit with no source spec prints
`ensures unspecified within E_u + 2 * (L_u)`) — it names a logical-error bound for a state it does
not specify, so `ppmSpecSat` is still unstatable for it.  Held to the parsed text rather than
asserted in prose. -/
theorem exDJ_program_spec_is_unspecified_and_resource :
    (exDJ.specs.find? (fun s => s.1 == "program")).map Prod.snd
      = some ["  ensures    unspecified  within ||Tr_anc(.)||_1 <= \
2 * (pL * N_L + pT * N_T + pI * N_I)",
        "  resource   { meas: 19·n+6, frame: 21·n+7, \
magicT: 0, synthEps: 0, bound: upper }"] := by decide

/-- ★ …and the gadget's block likewise, with the gadget's own logical-error term. -/
theorem exDJ_gadget_spec_is_unspecified_and_resource :
    (exDJ.specs.find? (fun s => s.1 == "djOracle")).map Prod.snd
      = some ["  ensures    unspecified  within ||Tr_anc(.)||_1 <= \
2 * (pL * NL_djOracle(n, a) + pT * NT_djOracle(n, a) + pI * N_I)",
        "  resource   { meas: 6·n, frame: 8·n, magicT: 0, synthEps: 0 }"] := by decide

/-- ⚠⚠ **EVERY SPEC BLOCK IN THE FILE IS EXACTLY TWO LINES LONG.**  With the two theorems above
naming what those lines ARE, this settles the content over ALL blocks rather than over the two this
file happens to spell out: there is no room for a semantic clause anywhere.

⚠ STATED AS A LENGTH, NOT AS `startsWith`.  A predicate form (*"no line opens `requires` …"*) reads
better and does NOT reduce in the kernel — `String.trim`/`String.startsWith` walk `String.Pos`,
which `decide` gets stuck on.  The `#guard` below carries that phrasing at the compiler. -/
theorem exDJ_every_spec_block_is_two_lines :
    exDJ.specs.map (fun s => s.2.length) = [2, 2] := by decide

/-! ⚠ the same fact in the phrasing a reader wants, at the COMPILER (see above for why not the
kernel): no `requires`/`assumes`/`outcomes` line, and every `ensures` line is `ensures unspecified`. -/
#guard exDJ.specs.all (fun s => s.2.all (fun l =>
  !(l.trim.startsWith "requires" || l.trim.startsWith "assumes"
    || l.trim.startsWith "outcomes")
  && (!l.trim.startsWith "ensures" || (l.replace " " "").startsWith "ensuresunspecifiedwithin")))

/-- ★ THE ANTI-VACUITY FOR §2: the file DOES claim two of the five cost keys, so the bound above is
not a statement about the empty set.

⚠ AND `frame` IS NOT ONE OF THEM.  The artifact writes `frame`; the checker's key is `correct`.
So the `frame` column is DECLARED AND NEVER VERIFIED — a hole in the checker, not in the file, and
the reason a green `specPPMCostOK` on any Exercise is weaker than it looks. -/
theorem exDJ_claims_two_cost_keys :
    resourceKeysPresent exDJ = ["meas", "magicT"] := by decide

end FormalRV.Examples.DJ.PPMResource
