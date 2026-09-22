/-
  FormalRV.System.Compile
  ───────────────────────
  **SCHEDULING THE SOURCE PROGRAM — a compiler, not a transcription.**

  ## ⚠ THE GAP THIS CLOSES

  `ShorSchedule.shorFullP` is a hand-authored `SysProg`.  NO theorem connected it to `shorI`, the
  parametric Shor the QEC layer actually reasons about.  The only link was numerical: the FTQ-VM's
  count on the printed listing and `progMagic rsaEnv (compileK L d shorI)` both give
  `297 700 515 840`.  That is real evidence — it would catch a wrong rotation weight — but a
  schedule with the right magic-state count and the WRONG WIRES passes it unchanged.

  So the audited artifact rested on a hand transcription.  This module replaces the transcription
  with a function, and the coincidence with a theorem.

  ## THE COMPILER

  `sched d : QecProgS → SysProg`, structure-preserving in the same sense `compileK` is: `seq ↦ seq`
  with the second operand SHIFTED past the first, `forRange ↦ forRange` with the same variable, the
  same symbolic bounds, and a PERIOD derived from the body's own span rather than supplied.

  Deriving the period is the whole content.  A hand-written schedule can declare any period it
  likes and the VM will check it; a compiled one cannot declare a period the body does not fit in.

  ## ⚠ WHAT IS AND IS NOT COVERED

  `sched` handles every `QecStmtS` constructor, and the WHOLE of `shorI` — modular exponentiation
  AND the triangular inverse QFT.  §1b is what makes the second possible: a `forRange` carries ONE
  period for all its trips, so a body whose span varies with the loop variable (the IQFT's inner
  bound is `rotWeight (i − k)`) needs a period that DOMINATES every trip, and `spanCapAll` builds
  one with `spanCapCore_sound` behind it.

  ⚠ THE PERIODS ARE UPPER BOUNDS.  The compiled schedule is CORRECT and may be slower than optimal;
  a period that is too long never creates a conflict.  Every runtime figure derived from it is
  therefore an upper bound on what THIS SCHEDULE achieves, not a lower bound on what the algorithm
  requires.  §5 proves the domination against the period `sched` actually emits.

  ⚠ WHAT IS *NOT* PROVED: that the schedule computes anything.  This module is about resources and
  causality.  See `SYSTEM_MODEL_ASSUMPTIONS.md` §4.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §6.
-/
import FormalRV.QEC.Kernel.Compile
import FormalRV.QEC.Kernel.Resource
import FormalRV.System.Schedule
import FormalRV.System.SysProg
import FormalRV.Verifier.ProofGate

namespace FormalRV.System.Compile

-- ⚠ RAISED FOR THE WHOLE FILE.  A magic block is now THREE ops (reset, route, draw), so a
-- `magicCCZ` is 24 nested `seq`s and `lastEndAt` unfolds to a 24-deep `max` chain.  The
-- proofs are unchanged in shape; only the term size grew.
set_option maxHeartbeats 2000000

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.System.SysProg

/-! ## §1. Spans — how long a source construct occupies its wires. -/

/-- Cycles ONE magic-state teleportation holds its data wires: `d` rounds of merge plus the syscall
round trip.  ⚠ NOT the distillation latency — with a warm bank the state already exists, and
charging the consumer for it is the double-count `ShorSchedule.blockCyclesF` used to make. -/
def holdCycles (d : Nat) : Nat := d + 2

/-! ### The system-call cost model.

⚠ DEFINED BUT NOT YET EMITTED, AND THAT IS DELIBERATE.  Wiring `schedStmt` to emit `allocAncilla`
and `route` breaks the C1 flagship theorem: `schedStmt_syscalls` equates `progSyscalls` to
`stmtDraws`, so two extra syscalls per magic block make it FALSE, and `sched_matches_compiled`
falls with it.  Restating C1 against a magic-specific walk (rather than the all-syscall one) is the
prerequisite, and it moves the reported syscall figure, which `crosscheck_shor` compares against the
VM.  That is a deliberate change to a headline number and is staged separately.

⚠ THESE TWO ARE THE COMPILER'S HALF OF A SEAM, AND THE HEADER WILL CLOSE IT.  The VM computes a route's
and a reset's duration as `base + per_qubit x n` from `SystemParams`; `opHold` is keyed on the
opcode alone and cannot express the `n`.  Rather than let the two drift, the emitted listing now
CARRIES the cost model in its provenance header (`alloc=B+Pn route=B+Pn`) and `check_provenance`
compares it against the machine, exactly as it already does for `d`, the bank size and the hold
table.  A compiled listing therefore cannot be priced on a machine whose routing or reset costs
differ from the ones its schedule was built with.

The base terms are `d` because that is the one defensible anchor available: a reset or a
rearrangement that carries the code's distance costs what one logical operation on that patch costs.
Both are OURS — neither paper states either — and the slopes are declared beside them. -/

/-- Cycles to make `n` ancilla fresh: `d + n`.  Reset is per qubit, so the slope is 1. -/
def allocHold (d n : Nat) : Nat := d + n

/-- Cycles to bring `n` qubits mutually together: `d + 3n`. -/
def routeHold (d n : Nat) : Nat := d + 3 * n

/-- ⚠ NOT YET EMITTED — see the header note above.  The prologue a joint operation WILL pay once
`schedStmt` emits the two syscalls: make the ancilla fresh, then bring the pair together.  A magic
block names two wires, so `n = 2` in the routing term. -/
def blockPrologue (d : Nat) : Nat := allocHold d 1 + routeHold d 2

/-- Stride between two DEPENDENT magic draws: the hold plus the reaction.

⚠ THE COMPILER GOT THIS WRONG AND THE VM CAUGHT IT.  `sched` first placed the eight blocks of a
`magicCCZ` `holdCycles d` apart — correct if the wires were the only constraint.  They are marked
`adaptive`, so the next block's BASIS comes from the previous outcome and cannot be chosen until it
resolves; the expander answered `ReactionViolation` on the compiled listing.  A compiler that emits
a schedule its own VM rejects is the right kind of failure: it was caught by the checker rather
than by inspection.

⚠ AND THAT NARRATIVE IS ABOUT A BLOCK THAT NAMED ALL THREE DATA WIRES.  `cczOps` below names only
`[q, m]`, so the eight blocks of a `magicCCZ` fall into three interleaved chains `a,b,c,a,b,c,a,b`
and CONSECUTIVE blocks share no wire — the VM's reaction check therefore relates blocks THREE apart
in the compiled listing, and adjacent blocks only in the hand-written `ShorSchedule.tBlockOpP`,
which names all four sites.  Measured with the bank removed as a constraint, spacing the compiled
blocks at `holdCycles 27 = 29` PASSES where the hand-written shape raises `ReactionViolation`.  So
the reaction term here is conservative rather than forced: at `F = 1` it is invisible entirely —
`strideF 27 react 1 = 135` for every `react ≤ 106`, and the shipped listing reports identically at
`resolve_extra = 10` and `0`.  What forces the 135-cycle spacing is `⌈135/F⌉`.
See `SYSTEM_MODEL_ASSUMPTIONS.md` §C2, seam 4. -/
def stride (d react : Nat) : Nat := holdCycles d + react

/-- Stride between two magic draws on a bank of `F` factories.

⚠ **THE COMPILER WAS BANK-BLIND AND THE HAND-WRITTEN SCHEDULE WAS NOT** — a regression found in
review.  `stride` alone spaces draws by hold + reaction, right only if a state is always ready; a
bank of `F` delivers one every `⌈135/F⌉`, and at `F = 1` that is 135 against a stride of 39.  The
compiled listing consumed 8 states per 312-cycle repeat from a bank that could make 2, and
`MagicNotReady` was the correct answer.  Whichever BINDS is the stride — the same `max`
`ShorSchedule.blockCyclesF` uses. -/
def strideF (d react F : Nat) : Nat := max (stride d react) ((135 + F - 1) / F)

/-- Magic states one statement draws.  ⚠ **EIGHT for a `magicCCZ`**, matching
`FormalRV.QEC.Kernel.Compile.compileStmt`'s Cain–Xu lowering — three would be the count if a `|CCZ⟩` state were
supplied whole, and that is the source layer's assumption, not the compiled one. -/
def stmtDraws : QecStmtS → Nat
  | .magicT _ _ => 1
  | .magicCCZ _ _ _ _ _ _ => 8
  | _ => 0

/-- Cycles a statement occupies. -/
def stmtSpan (d react F : Nat) : QecStmtS → Nat
  | .magicT _ _ => strideF d react F
  | .magicCCZ _ _ _ _ _ _ => 8 * strideF d react F
  | .meas _ _ => d
  | .measSel _ _ _ _ => d
  | .frameUpd _ => 0
  | .condFrame _ _ => 0

/-! ## §1b. ★★ A SOUND PERIOD FOR A BODY WHOSE SPAN VARIES WITH THE LOOP VARIABLE.

`spanE`'s `forRange` arm multiplies the trip count by the body span, which is exact only when that
span does not mention the loop variable.  The inverse QFT breaks this: its innermost bound is
`rotWeight (i − k) = 2(i−k) − 2`, so each trip of the `k` loop is a DIFFERENT length.

A `forRange`'s period is one number for every trip, so a varying body needs a period that DOMINATES
all of them.  `spanCap` builds one syntactically:

  * a variable equal to `v` becomes the loop's upper bound — `i < hi`, so `i ≤ hi`;
  * `a − b` becomes `a`, since `Nat` subtraction only ever decreases;
  * everything else is congruence.

⚠ THE RESULT IS AN UPPER BOUND, NOT THE TIGHT ONE.  The compiled schedule is CORRECT and may be
slower than necessary — periods too long never create a conflict.  Saying which of the two it is
matters: this is a soundness-preserving over-approximation, not a cost claim. -/

/-- `v` does not occur in `t`. -/
def vFree (v : String) : IdxExpr → Prop
  | .lit _ => True
  | .var w => w ≠ v
  | .add a b | .sub a b | .mul a b | .pow a b => vFree v a ∧ vFree v b
  -- ★ `div`/`mod`/`arr` ARRIVED WITH THE `.qec` LOWERING (`IdxExpr`'s own docstring: `testBit c n`
  --   IS `(c / 2^n) % 2`, so *"without these the entire DJ family is unlowerable"*).  Plain
  --   congruence here — occurrence is a syntactic question and every subterm is a position.
  | .div a b | .mod a b => vFree v a ∧ vFree v b
  | .arr _ i => vFree v i

  | .tableMax _ i => vFree v i
  | .ifLt x y a b => vFree v x ∧ vFree v y ∧ vFree v a ∧ vFree v b
  | .recBand lo hi st => vFree v lo ∧ vFree v hi ∧ vFree v st

/-- Every exponent in `t` is free of `v`.

⚠ NEEDED BECAUSE `pow` IS NOT MONOTONE IN ITS EXPONENT over `Nat`: `0^0 = 1 > 0 = 0^1`.  Raising
the exponent to its maximum is therefore NOT a sound upper bound in general, and `spanCap` leaves
exponents alone.  `spanE` never emits a `pow` at all, so this costs nothing in practice — but
assuming monotonicity here would have been a real hole. -/
def powOK (v : String) : IdxExpr → Prop
  | .lit _ => True
  | .var _ => True
  | .add a b | .sub a b | .mul a b => powOK v a ∧ powOK v b
  | .pow a b => powOK v a ∧ vFree v b
  -- ⚠⚠ **A DIVISOR IS EXACTLY AS DANGEROUS AS AN EXPONENT, AND FOR THE MIRROR-IMAGE REASON.**
  --   `pow` is not monotone in its exponent (`0⁰ = 1 > 0 = 0¹`), so `spanCapCore` leaves exponents
  --   alone.  `div` is ANTI-monotone in its divisor — raising `b` LOWERS `a / b` — so capping a
  --   divisor would produce a bound that is too SMALL, which is the direction that hides a
  --   conflict.  The divisor is therefore left alone too, and this predicate is what demands it be
  --   free of `v` so that leaving it alone is sound.
  | .div a b => powOK v a ∧ vFree v b
  -- ★ `mod` NEEDS NO CONDITION ON `b`: `a % b ≤ a` in `Nat` unconditionally (`Nat.mod_le`, and
  --   `a % 0 = a` is the boundary case that makes it hold everywhere).  So the divisor is DROPPED,
  --   exactly as `sub`'s subtrahend is.
  | .mod a b => powOK v a
  -- ⚠ A TABLE READ CANNOT BE CAPPED AT ALL.  `tSynth[e]` is DATA — `IdxExpr`'s docstring is explicit
  --   that it is *"a free array parameter … It is DATA, not a formula"* — so nothing syntactic
  --   bounds it as `e` grows.  `spanCapCore` leaves the whole node alone, which is sound only if its
  --   subscript cannot move with `v`.
  | .arr _ i => vFree v i

  | .tableMax _ i => vFree v i
  -- ⚠ NEITHER CONSTRUCTOR IS CAPPED: a comparison can flip a branch and a register decode is not
  --   monotone in its indices, so both are left whole and every sub-expression must be free of `v`
  --   — the same regime as a table read (never written by the `.sysprog` grammar; here for the carrier).
  | .ifLt x y a b => vFree v x ∧ vFree v y ∧ vFree v a ∧ vFree v b
  | .recBand lo hi st => vFree v lo ∧ vFree v hi ∧ vFree v st

/-- A syntactic upper bound on `t` as `v` ranges up to `hi`. -/
def spanCapCore (v : String) (hi : IdxExpr) : IdxExpr → IdxExpr
  | .lit n => .lit n
  | .var w => if w = v then hi else .var w
  | .add a b => .add (spanCapCore v hi a) (spanCapCore v hi b)
  | .sub a b => spanCapCore v hi a                 -- ⚠ a - b ≤ a in Nat: drop the subtrahend
  | .mul a b => .mul (spanCapCore v hi a) (spanCapCore v hi b)
  | .pow a b => .pow (spanCapCore v hi a) b
  -- ⚠ NUMERATOR CAPPED, DIVISOR UNTOUCHED — `a / b` rises with `a` and FALLS with `b`, so capping
  --   the divisor would lower the bound.  `powOK` demands the divisor be free of `v`.
  | .div a b => .div (spanCapCore v hi a) b
  -- ★ `a % b ≤ a` in `Nat`, so the divisor drops entirely — the same move `sub` makes.
  | .mod a b => spanCapCore v hi a
  -- ⚠ LEFT WHOLE.  A table entry has no syntactic bound; `powOK` demands its subscript be free
  --   of `v`, which makes leaving it alone an equality rather than an over-approximation.
  | .arr nm i => .arr nm i

  | .tableMax nm i => .tableMax nm i
  | .ifLt x y a b => .ifLt x y a b
  | .recBand lo hi st => .recBand lo hi st

/-- Cap over a whole context of enclosing loops, outermost last.

⚠ CAPPING ONLY THE IMMEDIATE VARIABLE IS NOT ENOUGH.  In the inverse QFT the `k` loop sits inside
the `i` loop, and capping only `k` leaves a period of `2*(i+1)*29` — still a function of `i`.  A
`forRange`'s period is read BEFORE its variable is bound, so a period that varies with an ENCLOSING
variable makes the start time quadratic and the whole affine analysis inapplicable; the summarizer
refused it outright.  Capping the full context makes the period a constant of the parameters. -/
def spanCapAll : List (String × IdxExpr) → IdxExpr → IdxExpr
  | [], t => t
  | (v, hi) :: rest, t => spanCapAll rest (spanCapCore v hi t)

/-- A `vFree` expression cannot tell whether `v` was rebound. -/
theorem eval_vFree (v : String) (i : Nat) (env : String → Nat) :
    ∀ t : IdxExpr, vFree v t → t.eval (upd env v i) = t.eval env := by
  intro t
  induction t with
  | lit n => intro _; rfl
  | var w => intro h; simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, upd, if_neg h]
  | add a b iha ihb => intro h; simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, iha h.1, ihb h.2]
  | sub a b iha ihb => intro h; simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, iha h.1, ihb h.2]
  | mul a b iha ihb => intro h; simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, iha h.1, ihb h.2]
  | pow a b iha ihb => intro h; simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, iha h.1, ihb h.2]
  | div a b iha ihb => intro h; simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, iha h.1, ihb h.2]
  | mod a b iha ihb => intro h; simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, iha h.1, ihb h.2]
  -- ★ The table lookup is applied to the SUBSCRIPT, so congruence on the subscript is the whole
  --   proof — whatever table environment is supplied.
  | idx nm i ih => intro h; simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, ih h]

  | tableMax nm i ih => intro h; simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, ih h]
  | ifLt x y a b ihx ihy iha ihb =>
      intro h; obtain ⟨hx, hy, ha, hb⟩ := h
      simp only [IdxExpr.eval_ifLt, ihx hx, ihy hy, iha ha, ihb hb]
  | recBand lo hi st ihlo ihhi ihst =>
      intro h; obtain ⟨hlo, hhi, hst⟩ := h
      simp only [IdxExpr.eval_recBand, ihlo hlo, ihhi hhi, ihst hst]

/-- **★★ THE BOUND IS SOUND** — at every trip value the body's span is at most the period. -/
theorem spanCapCore_sound (v : String) (hi : IdxExpr) (env : String → Nat) (i : Nat)
    (hle : i ≤ hi.eval env) :
    ∀ t : IdxExpr, powOK v t → t.eval (upd env v i) ≤ (spanCapCore v hi t).eval env := by
  intro t
  induction t with
  | lit n => intro _; exact Nat.le_refl _
  | var w =>
      intro _
      by_cases h : w = v
      · subst h; simpa [spanCapCore, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, upd] using hle
      · simp only [spanCapCore, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, upd, if_neg h]
        exact Nat.le_refl _
  | add a b iha ihb => intro h; exact Nat.add_le_add (iha h.1) (ihb h.2)
  | sub a b iha _ => intro h; exact Nat.le_trans (Nat.sub_le _ _) (iha h.1)
  | mul a b iha ihb => intro h; exact Nat.mul_le_mul (iha h.1) (ihb h.2)
  | pow a b iha _ =>
      intro h
      simp only [spanCapCore, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, eval_vFree v i env b h.2]
      exact Nat.pow_le_pow_left (iha h.1) _
  -- ★ The divisor is held FIXED by `vFree`, and `a / B` is monotone in `a`.
  | div a b iha _ =>
      intro h
      simp only [spanCapCore, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, eval_vFree v i env b h.2]
      exact Nat.div_le_div_right (iha h.1)
  -- ★ `a % b ≤ a` unconditionally, then the numerator's own bound.
  | mod a b iha _ =>
      intro h
      simp only [spanCapCore, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
      exact Nat.le_trans (Nat.mod_le _ _) (iha h)
  -- ★ Unchanged, and `vFree` on the subscript makes it an EQUALITY.
  -- ⚠ THE SUBSCRIPT IS NAMED `sub`, NOT `i`: the theorem already binds `i : Nat` as the trip value,
  --   and reusing the name shadows it so `eval_vFree v i …` silently takes the wrong argument.
  | idx nm sub _ =>
      intro h
      simp only [spanCapCore, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, eval_vFree v i env sub h]
      exact Nat.le_refl _

  | tableMax nm sub _ =>
      intro h
      simp only [spanCapCore, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, eval_vFree v i env sub h]
      exact Nat.le_refl _
  -- ★ Left whole, and every part is `vFree`, so the cap is an EQUALITY (`eval_vFree`).
  | ifLt x y a b _ _ _ _ =>
      intro h; simp only [spanCapCore]
      exact Nat.le_of_eq (eval_vFree v i env (.ifLt x y a b) h)
  | recBand lo hi' st _ _ _ =>
      intro h; simp only [spanCapCore]
      exact Nat.le_of_eq (eval_vFree v i env (.recBand lo hi' st) h)

/-- **Capping `v` ELIMINATES `v`** — given a bound that does not mention it, and `powOK`.

The workhorse for lifting `spanCapCore_sound` to a whole context: once capped, the expression no
longer depends on `v`'s binding, so the next cap can be applied in an environment where `v` is
irrelevant.

⚠ `powOK` IS REQUIRED, not decoration.  `spanCapCore` leaves EXPONENTS alone — because `pow` is not
monotone in its exponent over `Nat` (`0⁰ = 1 > 0 = 0¹`), which §1b records — so an exponent
mentioning `v` survives the cap and the conclusion fails.  `powOK v t` is exactly the condition that
no exponent mentions `v`, and it is the same predicate `spanCapCore_sound` already carries. -/
theorem spanCapCore_vFree (v : String) (hi : IdxExpr) (hhi : vFree v hi) :
    ∀ t : IdxExpr, powOK v t → vFree v (spanCapCore v hi t) := by
  intro t
  induction t with
  | lit n => intro _; trivial
  | var w =>
      intro _
      by_cases h : w = v
      · subst h; simpa [spanCapCore] using hhi
      · simp only [spanCapCore, if_neg h]; exact h
  | add a b iha ihb => intro hp; exact ⟨iha hp.1, ihb hp.2⟩
  | sub a b iha _ => intro hp; exact iha hp.1
  | mul a b iha ihb => intro hp; exact ⟨iha hp.1, ihb hp.2⟩
  | pow a b iha _ => intro hp; exact ⟨iha hp.1, hp.2⟩
  | div a b iha _ => intro hp; exact ⟨iha hp.1, hp.2⟩
  | mod a b iha _ => intro hp; exact iha hp
  | idx nm i _ => intro hp; exact hp

  | tableMax nm i _ => intro hp; exact hp
  | ifLt x y a b _ _ _ _ => intro hp; exact hp
  | recBand lo hi' st _ _ _ => intro hp; exact hp

/-- Rebinding a variable to the value it already has changes nothing. -/
theorem upd_self (env : String → Nat) (v : String) : upd env v (env v) = env := by
  funext w
  by_cases h : w = v
  · subst h; simp [upd]
  · simp [upd, h]

/-- `powOK` survives a cap, so caps can be composed. -/
theorem spanCapCore_powOK (v w : String) (hi : IdxExpr) (hhi : powOK w hi) :
    ∀ t : IdxExpr, powOK w t → powOK w (spanCapCore v hi t) := by
  intro t
  induction t with
  | lit n => intro _; trivial
  | var u =>
      intro _
      by_cases h : u = v
      · simpa [spanCapCore, h] using hhi
      · simp only [spanCapCore, if_neg h]; trivial
  | add a b iha ihb => intro hp; exact ⟨iha hp.1, ihb hp.2⟩
  | sub a b iha _ => intro hp; exact iha hp.1
  | mul a b iha ihb => intro hp; exact ⟨iha hp.1, ihb hp.2⟩
  | pow a b iha _ =>
      intro hp
      refine ⟨iha hp.1, ?_⟩
      -- the exponent is untouched by `spanCapCore`, so its freshness is unchanged
      exact hp.2
  -- ★ Same shape as `pow`: the divisor is untouched, so its freshness carries through.
  | div a b iha _ => intro hp; exact ⟨iha hp.1, hp.2⟩
  | mod a b iha _ => intro hp; exact iha hp
  -- ★ The whole node is untouched, so its side condition is literally the hypothesis.
  | idx nm i _ => intro hp; exact hp

  | tableMax nm i _ => intro hp; exact hp
  | ifLt x y a b _ _ _ _ => intro hp; exact hp
  | recBand lo hi' st _ _ _ => intro hp; exact hp

/-- **★★ THE CAP IS SOUND OVER A WHOLE CONTEXT, NOT JUST ONE VARIABLE.**

`spanCapCore_sound` bounds `t` as ONE loop variable ranges to its bound.  `schedIn` caps the entire
enclosing context (`spanCapAll`), because a period that still mentions an enclosing variable is not
a constant of the parameters — §1b's whole reason for existing.  This is that lemma, lifted.

The induction is over the context, innermost first, and each step uses `spanCapCore_sound` and then
`spanCapCore_vFree` to discard the variable just capped: after capping, the expression cannot see
that variable's binding, so the remaining caps may be applied in the OUTER environment.  That is
why the bound for each variable is evaluated in the environment where the inner ones are still
bound — which is exactly how a nested loop's bound behaves (`for k in 0 ..< i`). -/
theorem spanCapAll_sound : ∀ (ctx : List (String × IdxExpr)) (t : IdxExpr) (env : String → Nat),
    (∀ p ∈ ctx, vFree p.1 p.2) →                       -- no bound mentions its own variable
    (∀ p ∈ ctx, powOK p.1 t) →                         -- no exponent mentions a context variable
    (∀ p ∈ ctx, ∀ q ∈ ctx, powOK p.1 q.2) →            -- nor any exponent inside a bound
    (∀ p ∈ ctx, env p.1 ≤ p.2.eval env) →              -- every variable is within its bound
    t.eval env ≤ (spanCapAll ctx t).eval env := by
  intro ctx
  induction ctx with
  | nil => intro t env _ _ _ _; exact Nat.le_refl _
  | cons hd tl ih =>
      intro t env hfree hpow hbpow hin
      have hv : t.eval env ≤ (spanCapCore hd.1 hd.2 t).eval env := by
        have hle : env hd.1 ≤ hd.2.eval env := hin hd (by simp)
        have := spanCapCore_sound hd.1 hd.2 env (env hd.1) hle t (hpow hd (by simp))
        simpa [upd_self] using this
      refine Nat.le_trans hv ?_
      simp only [spanCapAll]
      exact ih (spanCapCore hd.1 hd.2 t) env
        (fun p hp => hfree p (by simp [hp]))
        (fun p hp => spanCapCore_powOK hd.1 p.1 hd.2
          (hbpow p (by simp [hp]) hd (by simp)) _ (hpow p (by simp [hp])))
        (fun p hp q hq => hbpow p (by simp [hp]) q (by simp [hq]))
        (fun p hp => hin p (by simp [hp]))

/-- **★★ AND ITS HYPOTHESES HOLD AT `shorI`'s OWN CONTEXTS** — the non-vacuity witness.

A lemma with three side conditions is worth nothing if the program cannot satisfy them.  These are
the two contexts `sched` actually builds for `shorI`: the modular-exponentiation nest
`t ⊂ a ⊂ j` with parameter bounds, and the inverse QFT's `k ⊂ i` where the INNER bound is the OUTER
VARIABLE (`for k in 0 ..< i`) — the case that makes `spanCapAll` necessary in the first place.

⚠ The `k ⊂ i` context is the one that matters: a bound mentioning an enclosing variable is exactly
what a single `spanCapCore` cannot handle, and it is why the period must be capped over the whole
context rather than one level. -/
theorem shor_contexts_satisfy_spanCapAll_hypotheses (env : String → Nat) :
    (∀ p ∈ [("t", IdxExpr.var "T"), ("a", .var "A"), ("j", .var "R")], vFree p.1 p.2)
      ∧ (∀ p ∈ [("k", IdxExpr.var "i"), ("i", .var "R")], vFree p.1 p.2)
      ∧ (∀ p ∈ [("t", IdxExpr.var "T"), ("a", .var "A"), ("j", .var "R")],
          ∀ q ∈ [("t", IdxExpr.var "T"), ("a", .var "A"), ("j", .var "R")], powOK p.1 q.2)
      ∧ (∀ p ∈ [("k", IdxExpr.var "i"), ("i", .var "R")],
          ∀ q ∈ [("k", IdxExpr.var "i"), ("i", .var "R")], powOK p.1 q.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro p hp <;> simp at hp
  · rcases hp with h | h | h <;> subst h <;> simp [vFree]
  · rcases hp with h | h <;> subst h <;> simp [vFree]
  · intro q hq; simp at hq; rcases hq with h | h | h <;> subst h <;> trivial
  · intro q hq; simp at hq; rcases hq with h | h <;> subst h <;> trivial

/-- Span of a whole program, symbolically. -/
def spanE (d react F : Nat) : QecProgS → IdxExpr
  | .skip => .lit 0
  | .stmt s => .lit (stmtSpan d react F s)
  | .seq a b => .add (spanE d react F a) (spanE d react F b)
  -- ⚠ `hi`, NOT `hi - lo`.  The trip offset is the ABSOLUTE loop index (`per · v`, as
  -- `summary.collect_sites` expands it), so a loop over `lo ..< hi` places its LAST trip at
  -- `(hi-1) · P` and ends at `hi · P` — not at `(hi - lo) · P`.  Measured on the VM: `for i in
  -- 2 ..< 5 every 100cy` has extent 401 while `(hi-lo)·P` = 300, so a `seq` after such a loop was
  -- shifted INTO it.  Same defect class as A5, one axis over: A5 was the nested-context case, this
  -- is the non-zero-`lo` case.  Latent in `shorI` — every one of its loops starts at 0, where the
  -- two agree — and `emitSpan_nil` plus a byte-identical regenerated listing confirm nothing
  -- shipped moves.
  | .forRange v _lo hi body => .mul hi (spanCapCore v hi (spanE d react F body))

/-- **THE SOURCE'S OWN MAGIC COUNT**, summed exactly over the loop's trip values — the same shape
as `Resource.progMagic`, but on `QecProgS` rather than the compiled `QECProg`. -/
def srcDraws (env : String → Nat) : QecProgS → Nat
  | .skip => 0
  | .stmt s => stmtDraws s
  | .seq a b => srcDraws env a + srcDraws env b
  | .forRange v lo hi body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => srcDraws (upd env v i) body)

/-! ## §2. The compiler. -/

/-- Shift every operation of a fragment later by `t`. -/
def shift (t : IdxExpr) : SysProg → SysProg
  | .skip => .skip
  | .op o => .op { o with startAt := ⟨.add t o.startAt.value, o.startAt.unit⟩ }
  | .seq a b => .seq (shift t a) (shift t b)
  | .forRange v lo hi p body => .forRange v lo hi p (shift t body)
  -- ★ A CALL SHIFTS BY ITS START TIME AND ITS BODY IS UNTOUCHED, which is the whole point of a
  --   gadget: the callee is compiled ONCE at trip-relative offsets, and every call site places it
  --   by moving one number.  Descending into the body — which this node does not carry — is what
  --   `.call` exists not to do.
  | .call nm args at' => .call nm args ⟨.add t at'.value, at'.unit⟩

/-- The eight teleportations a `magicCCZ` becomes, on the SAME wire pairs and in the SAME order as
`FormalRV.QEC.Kernel.Compile.compileStmt` — `(a,mA) (b,mB) (c,mC) (a,mA) (b,mB) (c,mC) (a,mA) (b,mB)`.  Matching
the order is what lets the resource theorem be proved by structural recursion rather than by
arithmetic that happens to agree. -/
def cczOps (d react F : Nat) (a b c mA mB mC : IdxExpr) : SysProg :=
  -- ⚠ A8: the factory index is `k % F`, not `k`.  It was `k`, so a compiled Toffoli claimed EIGHT
  -- factory positions whatever the bank size — including the 1-factory preset the compiled listing
  -- is priced against — and the VM never noticed because it checked double-booking but not
  -- MEMBERSHIP.  The eight blocks are serial (`strideF` apart, holding `d + 2`), so one factory
  -- serves all eight; a bank of `F` buys DELIVERY RATE, which lives in `factory_period`.
  let blk (k : Nat) (q m : IdxExpr) : SysProg :=
    .op { kind := .requestMagic 0, qubits := [Site.patchAt q, Site.patchAt m],
          startAt := ⟨.lit (k * strideF d react F), .us⟩, adaptive := true }
  .seq (blk 0 a mA) (.seq (blk 1 b mB) (.seq (blk 2 c mC) (.seq (blk 3 a mA)
    (.seq (blk 4 b mB) (.seq (blk 5 c mC) (.seq (blk 6 a mA) (blk 7 b mB)))))))

/-- One statement, scheduled at offset zero. -/
def schedStmt (d react F : Nat) : QecStmtS → SysProg
  | .magicT q m =>
      .op { kind := .requestMagic 0, qubits := [Site.patchAt q, Site.patchAt m],
            startAt := ⟨.lit 0, .us⟩, adaptive := true }
  | .magicCCZ a b c mA mB mC => cczOps d react F a b c mA mB mC
  | .meas _ op =>
      .op { kind := .measure 0, qubits := op.wires.map Site.patchAt, startAt := ⟨.lit 0, .us⟩ }
  | .measSel _ _ opT _ =>
      -- ⚠ ADAPTIVE: selective destruction chooses its axis from earlier outcomes, so it cannot
      -- start until they resolve.  This is the one source constructor that is inherently
      -- reaction-limited, and the marker is where that becomes checkable.
      .op { kind := .measure 0, qubits := opT.wires.map Site.patchAt,
            startAt := ⟨.lit 0, .us⟩, adaptive := true }
  | .frameUpd _ => .skip
  | .condFrame _ _ => .skip

/-- The extent the EMITTED schedule actually occupies, in the enclosing context `ctx`.

⚠ A5 — `spanE` IS NOT THAT EXTENT ONCE A LOOP IS NESTED, AND `seq` WAS SHIFTING BY `spanE`.
`spanE`'s `forRange` arm caps only the loop's OWN variable (`spanCapCore v hi`), while `schedIn`
emits the period `spanCapAll ((v,hi) :: ctx)` — capped over the whole enclosing context, hence
LARGER whenever `ctx ≠ []`.  So for a source of shape `forRange i (seq (forRange k …) rest)` the
`rest` was shifted by less than the `k`-loop's real extent and placed INSIDE it.  In the inverse QFT
that gap is a factor `(R+1)/(i+1)`.

The documented reassurance was backwards, too: capping enclosing variables "only makes the period
larger — extra conservatism" is conservatism FOR THAT LOOP and an UNDER-SHIFT for its successor.
Over-approximating a span is safe exactly when the same expression is used for both, and it was not.

⚠ `shorI` never has a `seq` after a nested loop, so this was LATENT — nothing in the shipped figures
moved, and `emitSpan_nil` below proves the top-level case is unchanged.  Nothing excluded it either,
which is the reason to fix it rather than note it. -/
def emitSpan (d react F : Nat) (ctx : List (String × IdxExpr)) : QecProgS → IdxExpr
  | .skip => .lit 0
  | .stmt s => .lit (stmtSpan d react F s)
  | .seq a b => .add (emitSpan d react F ctx a) (emitSpan d react F ctx b)
  | .forRange v _lo hi body =>
      -- ⚠ `hi`, not `hi - lo` — see `spanE`.
      .mul hi (spanCapAll ((v, hi) :: ctx) (spanE d react F body))

/-- **THE SCHEDULER.**  Structure-preserving; the period of every loop is DERIVED. -/
def schedIn (d react F : Nat) (ctx : List (String × IdxExpr)) : QecProgS → SysProg
  | .skip => .skip
  | .stmt s => schedStmt d react F s
  | .seq a b =>
      -- ⚠ A5: shift by the extent the schedule EMITS in this context, not by `spanE`.
      .seq (schedIn d react F ctx a) (shift (emitSpan d react F ctx a) (schedIn d react F ctx b))
  | .forRange v lo hi body =>
      -- ⚠ The period DOMINATES every trip's span rather than equalling it.  For a body whose span
      -- is loop-variable-free the two coincide; for a triangular nest the cap is the only thing
      -- expressible, since a `forRange` has ONE period for all its trips.
      .forRange v lo hi ⟨spanCapAll ((v, hi) :: ctx) (spanE d react F body), .us⟩
        (schedIn d react F ((v, hi) :: ctx) body)

/-! ## §5b. ★★ THE SPAN IS ABOUT THE EMITTED OPS — closing the "spanE has no consumer" seam.

⚠ THE COMPLAINT THIS ANSWERS.  Both review documents record it as the load-bearing open seam:
`spanE` / `spanCapCore` / `spanCapAll` had **zero references anywhere outside this file**, so
`sched_period_dominates` was a relation between two EXPRESSIONS and said nothing about the program
`sched` emits.  A reviewer who grepped for `spanE`'s consumers found none, and was right to call the
step from "period ≥ span" to conflict-freedom prose rather than composition.

What was missing is a notion of WHEN THE EMITTED OPS END.  `SysProg` deliberately carries no
durations — the machine supplies them (`SysProg.lean` §"WHAT THE PROGRAM MAY AND MAY NOT SAY") — so
the honest object is the COMPILER'S OWN hold model, the same one `stmtSpan` is built from.  That is
what `opHold` and `lastEndAt` are, and `schedStmt_ops_fit_span` is the first theorem in this
development that mentions BOTH an emitted `SysProg` and a span.

⚠ WHAT THIS STILL DOES NOT CLOSE (seam 2, stated rather than implied): `opHold` is the compiler's
duration model, and the VM checks against `Machine.durations`.  They agree at d = 27 and nothing
here checks that they agree — that reconciliation is still by hand across a language boundary. -/

/-- Cycles an emitted op holds its wires, in the COMPILER's model — the model `stmtSpan` is built
from.  ⚠ Not the machine's: `Machine.durations` is the VM's table and the two are reconciled by
hand (seam 2). -/
def opHold (d : Nat) : SysOpKind → Nat
  -- ⚠ THE FIVE OPCODES THE COMPILER EMITS.  `release_route` and `free_patch` GIVE a
  --   resource back - a bookkeeping write, one cycle.  A `seam` is a surgery and holds for
  --   a route's time; `inject_state` and `ppm_rotate` for a factory draw's.
  | .ppmRotate _ _ _ _ => holdCycles d
  | .requestMagic _ => holdCycles d
  | .measure _ => d
  | .gate2q _ => d
  | .gate1q _ => 1
  -- [!!!] `allocHold`, NOT `1`.  The canonical `request_ancilla count=E` IS the operation the
  --   older dialect spelled `alloc_ancilla`: `Rules2` schedules it at `reset_ns` and
  --   `Sys_ast.count` charges it to BOTH `requests` and `allocs`.  Merging the two arms and
  --   keeping the old `requestAncilla` cost of ONE CYCLE silently re-priced every reset in
  --   every listing - and the reset is the most frequent operation in the machine, paid once
  --   per check per round.  Caught by `criticalPathFast P3 srTasks`, which moved off 6525.
  | .requestAncilla _ => allocHold d 1
  -- ⚠ SEAM 2, WIDENED — AND SAID PLAINLY RATHER THAN PAPERED OVER.  The VM's cost for these two is
  -- AFFINE IN THE OPERAND COUNT (`Machine.dur_of`: `base + per_qubit x n`), because bringing `n`
  -- qubits together, or resetting `n` of them, is not the job of doing it for two.  `opHold` is
  -- keyed on the KIND alone and cannot express that.  `d` is the base term only.
  --
  -- ⚠ THIS IS SOUND ONLY WHILE THE COMPILER EMITS NEITHER, WHICH IT CURRENTLY DOES NOT — `schedStmt`
  -- emits `requestMagic` and `measure` and nothing else.  The moment it emits a `route` or an
  -- `allocAncilla`, `opHold` must take the arity too, or the compiler's span arithmetic and the VM's
  -- occupancy will disagree by `per_qubit x n` per op.  Recorded here because a seam that is known
  -- and written down is a different object from one that is discovered later.
  -- ⚠ ARITY-EXACT FOR WHAT THE COMPILER EMITS, and that is why the seam closes rather than widens.
  -- The VM's cost is `base + per_qubit x n`; this table is keyed on the opcode alone.  `schedStmt`
  -- emits `allocAncilla` on exactly ONE wire (the magic patch) and `route` on exactly TWO (the data
  -- patch and that magic patch), so the two agree on every op the compiler actually produces.
  -- `magic_block_arities` pins those arities, so a future emission at a different width fails the
  -- build rather than drifting silently.
  | .route => routeHold d 2
  -- ★ THE ARITY-AWARE FORM IS `opHoldA` BELOW.  This table stays because `sched_matches_compiled`
  --   and the span arithmetic are stated against it at the arities `schedStmt` emits; a physical
  --   lowering, which routes an ancilla together with up to four data qubits, must use `opHoldA`.
  | .decodeSyndrome _ => d
  -- ⚠ ONE, NOT ZERO.  This read `0` — classical bookkeeping, no physical operation — and that is a
  -- ZERO-DURATION OCCUPANCY, the exact cheat `VM.Occ.OK` requires `0 < dur` to forbid and
  -- `VM.zero_duration_hides_conflicts` exhibits: an interval of length 0 overlaps nothing, so a
  -- prover could hide every conflict by declaring it.  `opHold` fed `toTrace`, so the violation was
  -- one step from a `Trace` the ownership check would wave through.  Found by comparing this table
  -- against the VM's `Machine.durations`, which had 1 all along — seam 2 catching a defect on its
  -- first use, in the LEAN half.
  | .pauliFrameUpdate => 1
  -- ★ ONE SYNDROME ROUND, in the legacy CYCLE unit this table speaks.
  -- ⚠ `schedStmt` never emits an `idleExtract` — it is inserted at the SYSTEM layer,
  --   and `QParamSpecSys.opHoldNs` is what actually prices it, in nanoseconds.
  | .idleExtract _ _ => d + 1

/-- **THE ARITY-AWARE HOLD.**  `opHold` keyed on the opcode alone, and `Machine.dur_of` prices a
`route` and an `allocAncilla` as `base + per_qubit × n`.  `opHold`'s own comment records that the
table is sound ONLY while the compiler emits neither at any other width:

> ⚠ THE MOMENT IT EMITS A `route` OR AN `allocAncilla`, `opHold` MUST TAKE THE ARITY TOO, or the
> compiler's span arithmetic and the VM's occupancy will disagree by `per_qubit x n` per op.

A physical lowering emits exactly those: one `allocAncilla` per syndrome ancilla and one `route`
bringing that ancilla together with the up-to-four data qubits in its check's support.  At arity 5
the keyed table answers `routeHold d 2 = d + 6` where the truth is `routeHold d 5 = d + 15` — an
under-count of 9 cycles on EVERY check of EVERY round, which is the direction that flatters.

★ `opHold` is left exactly as it was: `sched_matches_compiled` and the span theorems are stated
against it at the arities `schedStmt` emits, and `opHold_eq_opHoldA_at_compiler_arities` below
pins that the two agree there. -/
def opHoldA (d : Nat) (arity : Nat) : SysOpKind -> Nat
  | .route => routeHold d arity
  | k => opHold d k

/-- The hold of an ACTUAL instruction, which knows its own operand count. -/
def opHoldOf (d : Nat) (o : FormalRV.System.SysProg.SysOp) : Nat :=
  opHoldA d o.qubits.length o.kind

/-- ★ THE TWO AGREE AT THE ARITIES THE COMPILER EMITS — 1 for `allocAncilla`, 2 for `route`, which
is what `magic_block_arities` pins.  So adding the arity-aware form changes NO existing number. -/
theorem opHold_eq_opHoldA_at_compiler_arities (d : Nat) :
    opHoldA d 1 (.requestAncilla (.lit 1)) = opHold d (.requestAncilla (.lit 1))
    /\ opHoldA d 2 .route = opHold d .route := ⟨rfl, rfl⟩

/-- ⚠ AND THEY DISAGREE AWAY FROM THEM — so the arity is load-bearing, not decoration. -/
theorem route_hold_grows_with_arity (d : Nat) :
    opHoldA d 5 .route = d + 15 /\ opHold d .route = d + 6 := ⟨rfl, rfl⟩


/-- The latest cycle any emitted op RELEASES its wires, at a given binding.

Evaluated rather than symbolic because the bound needs `max`, and `IdxExpr` has no `max`
constructor — a `.add` would over-approximate and break the very inequality being proved. -/
def lastEndAt (d : Nat) (env : String → Nat) : SysProg → Nat
  | .skip => 0
  | .op o => o.startAt.value.eval env + opHold d o.kind
  | .seq a b => max (lastEndAt d env a) (lastEndAt d env b)
  | .forRange _ _ _ _ _ => 0    -- loops are handled by `sched_forRange_ops_fit` below
  -- ⚠ ZERO, AND FOR A DIFFERENT REASON THAN THE LOOP ABOVE.  A loop's extent is recoverable here
  --   and is deliberately deferred; a CALL's is not recoverable at all, because this function has
  --   no gadget table and `.call` does not carry its body.  `sched` emits no calls, so this arm is
  --   unreachable from the compiler — the arm that CAN see a callee's extent is
  --   `QParamSpecSys.windows`, which takes the gadget table as an argument.
  | .call _ _ _ => 0

/-- **★★ EVERY OP A STATEMENT EMITS RELEASES ITS WIRES WITHIN THAT STATEMENT'S SPAN.**

Unconditional, for every source constructor and every `d react F`.  This is the base case that was
missing: it is what makes `stmtSpan` — and hence `spanE`, which is built from it — a statement
about the emitted program rather than about itself.

The `magicCCZ` arm is the content: eight blocks placed at `k · strideF` each holding
`holdCycles d`, so the last releases at `7 · strideF + (d + 2)`, and the span is `8 · strideF`.
The inequality is exactly `d + 2 ≤ strideF`, which holds because `strideF ≥ stride = d + 2 + react`. -/
theorem schedStmt_ops_fit_span (d react F : Nat) (env : String → Nat) (s : QecStmtS) :
    lastEndAt d env (schedStmt d react F s) ≤ stmtSpan d react F s := by
  have hs : holdCycles d ≤ strideF d react F :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
  cases s with
  | magicT q m => simpa [schedStmt, lastEndAt, opHold, stmtSpan, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using hs
  | magicCCZ a b c mA mB mC =>
      simp only [schedStmt, cczOps, lastEndAt, opHold, stmtSpan, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
      omega
  | meas _ op => simp [schedStmt, lastEndAt, opHold, stmtSpan, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  | measSel _ _ opT _ => simp [schedStmt, lastEndAt, opHold, stmtSpan, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  | frameUpd _ => simp [schedStmt, lastEndAt, stmtSpan]
  | condFrame _ _ => simp [schedStmt, lastEndAt, stmtSpan]

/-- **★ AND THE SPAN IS THE TIGHT ONE FOR A `magicCCZ`** — the eight blocks really do use
`7 · strideF + blockPrologue d + holdCycles d` of the `8 · strideF` charged, so the bound above is
not vacuous slack.

⚠ AT `d = 27, react = 10, F = 1` that is 974 of 1080.  Once the prologue is emitted it becomes
1035 of 1080 — the reset (28) and rearrangement (33) the schedule always needed and never paid
for — and `stride` must widen to `blockPrologue d + holdCycles d + react` to match. -/
theorem magicCCZ_ops_end_at (d react F : Nat) (env : String → Nat) (a b c mA mB mC : IdxExpr) :
    lastEndAt d env (cczOps d react F a b c mA mB mC)
      = 7 * strideF d react F + holdCycles d := by
  simp only [cczOps, lastEndAt, opHold, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  omega

/-- A cap over any context leaves a LITERAL alone — nothing in `spanCapCore` touches `.lit`. -/
theorem spanCapAll_lit (n : Nat) : ∀ ctx : List (String × IdxExpr),
    spanCapAll ctx (.lit n) = .lit n := by
  intro ctx
  induction ctx with
  | nil => rfl
  | cons hd tl ih => simpa [spanCapAll, spanCapCore] using ih

/-- The arithmetic of trip containment: a trip that starts at `i · per` and lasts at most `per`
finishes inside `n · per`, for every `i < n`. -/
theorem trip_fits (per n i b : Nat) (hi : i < n) (hb : b ≤ per) : i * per + b ≤ n * per := by
  calc i * per + b ≤ i * per + per := Nat.add_le_add_left hb _
    _ = (i + 1) * per := by ring
    _ ≤ n * per := Nat.mul_le_mul_right _ hi

/-- **★★ EVERY TRIP OF A COMPILED LOOP RELEASES ITS WIRES INSIDE THE LOOP'S OWN EXTENT.**

This is the composition the seam wanted, and for a statement body it needs NO HYPOTHESIS: the
period `schedIn` emits for such a body is `spanCapAll ctx (.lit (stmtSpan …))`, which is that
literal (`spanCapAll_lit`) — so "the period dominates the body" holds by construction rather than
by assumption, and `schedStmt_ops_fit_span` supplies the body bound.

Read together with `schedStmt_ops_fit_span`: the ops of trip `i` start at `i · period`, release
their wires by `i · period + stmtSpan`, and that is `≤ trips · period` — the loop's whole extent.
No trip spills into the next, and none spills past the loop.

⚠ STATED FOR A STATEMENT BODY.  A nested `forRange` body needs `lastEndAt`'s loop arm, which is
deliberately `0` rather than a guess; that case is still open and is not claimed here. -/
theorem sched_forRange_stmt_trip_fits (d react F : Nat) (env : String → Nat)
    (v : String) (lo hi : IdxExpr) (ctx : List (String × IdxExpr)) (s : QecStmtS)
    (i : Nat) (hilt : i < hi.eval env - lo.eval env) :
    i * ((spanCapAll ((v, hi) :: ctx) (spanE d react F (.stmt s))).eval env)
        + lastEndAt d (upd env v i) (schedStmt d react F s)
      ≤ (hi.eval env - lo.eval env)
          * ((spanCapAll ((v, hi) :: ctx) (spanE d react F (.stmt s))).eval env) := by
  have hlit : (spanCapAll ((v, hi) :: ctx) (spanE d react F (.stmt s))).eval env
      = stmtSpan d react F s := by
    simp only [spanE, spanCapAll, spanCapCore, spanCapAll_lit, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  rw [hlit]
  exact trip_fits _ _ _ _ hilt (schedStmt_ops_fit_span d react F (upd env v i) s)

/-! ## §5c. ★★ THE COMPILED BODY, AS A `Trace` — closing the denotation half of the seam.

⚠ THE OTHER HALF OF THE COMPLAINT.  `body_fits_no_cross_trip_conflict` (`Schedule.lean`) proves that
a body fitting its period cannot conflict with the next trip — but it consumes a `Trace`, a list of
concrete `Occ`s, and **no `SysProg → Trace` function existed anywhere**.  So the conflict result and
the compiler lived in different worlds and the bridge between them was prose.

`toTrace` is that function, at the compiler's own duration model.  With it,
`compiled_body_no_cross_trip_conflict` below applies the EXISTING conflict theorem to the object
`sched` actually emits — which is what "composition rather than prose" means. -/

/-- **★★ NO EMITTED OCCUPANCY HAS ZERO DURATION** — `VM.Occ.OK`'s requirement, discharged for the
compiler's own duration model rather than assumed.

⚠ THIS FAILED WHEN FIRST STATED.  `opHold .pauliFrameUpdate` was `0`, which is precisely the cheat
`VM.zero_duration_hides_conflicts` exhibits: a zero-length interval overlaps nothing, so every
conflict can be hidden by declaring one.  `opHold` feeds `toTrace`, so that was one step away from a
`Trace` the ownership check would pass vacuously. -/
theorem opHold_pos (d : Nat) (hd : 0 < d) (k : SysOpKind) : 0 < opHold d k := by
  cases k <;> simp [opHold, holdCycles, allocHold, routeHold] <;> omega

/-- The compiled program as a `Trace`, at a binding, under the compiler's own hold model.

⚠ Durations come from `opHold`, not from a machine: `SysProg` carries none by design.  That is
seam 2 and it is unchanged — this closes the DENOTATION gap, not the duration-model one. -/
def toTrace (d : Nat) : SysProg → (String → Nat) → VM.Trace
  | .skip, _ => []
  | .op o, env => [{ qubits := o.qubits.map (fun q => q.idx.eval env),
                     start := o.startAt.value.eval env,
                     dur := opHold d o.kind }]
  | .seq a b, env => toTrace d a env ++ toTrace d b env
  | .forRange v lo hi per body, env =>
      -- ⚠ THE OFFSET USES THE ABSOLUTE LOOP INDEX, matching the VM's own expansion
      -- (`summary.collect_sites`: `base + Affine.of(0, {var: per})`, i.e. `per · v`).  Trip `v = i`
      -- is shifted by `i · per`, NOT by `(i - lo) · per`.  Getting this wrong would make every
      -- theorem below true of a program the VM does not run.
      ((List.range (hi.eval env - lo.eval env)).map (fun k =>
        VM.shift ((lo.eval env + k) * per.value.eval env)
          (toTrace d body (upd env v (lo.eval env + k))))).flatten
  -- ⚠⚠ AN UNRESOLVED CALL CONTRIBUTES NO INTERVALS, WHICH IS AN OWNERSHIP CHECK THAT SEES NOTHING.
  --   `VM.Occ.OK` over a trace containing no interval passes vacuously, so a listing whose work sits
  --   inside gadgets would be waved through here.  `sched` emits no calls, so this arm is
  --   unreachable from the compiler; a caller holding a `.call` must `QParamSpecSys.resolve` it
  --   first, and `SysProg.hasCall` is the predicate that says whether it did.
  | .call _ _ _, _ => []

/-- **★★ THE COMPILED BODY OF A STATEMENT FITS THE PERIOD `sched` EMITS FOR IT.**

Stated over `Schedule.bodyFitsPeriod`, the exact predicate `body_fits_no_cross_trip_conflict`
consumes.  Unconditional, every constructor. -/
theorem compiled_stmt_fits_period (d react F : Nat) (env : String → Nat) (s : QecStmtS) :
    Schedule.bodyFitsPeriod (toTrace d (schedStmt d react F s) env) (stmtSpan d react F s) = true := by
  have hs : holdCycles d ≤ strideF d react F :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
  cases s with
  | magicT q m =>
      simp only [schedStmt, toTrace, Schedule.bodyFitsPeriod, opHold, stmtSpan, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand,
                 List.all_cons, List.all_nil, decide_eq_true_eq, Bool.and_true]
      omega
  | magicCCZ a b c mA mB mC =>
      simp only [schedStmt, cczOps, toTrace, Schedule.bodyFitsPeriod, opHold, stmtSpan,
                 IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, List.all_append, List.all_cons, List.all_nil,
                 decide_eq_true_eq, Bool.and_true, Bool.and_eq_true]
      omega
  | meas _ op =>
      simp only [schedStmt, toTrace, Schedule.bodyFitsPeriod, opHold, stmtSpan, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand,
                 List.all_cons, List.all_nil, decide_eq_true_eq, Bool.and_true]
      omega
  | measSel _ _ opT _ =>
      simp only [schedStmt, toTrace, Schedule.bodyFitsPeriod, opHold, stmtSpan, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand,
                 List.all_cons, List.all_nil, decide_eq_true_eq, Bool.and_true]
      omega
  | frameUpd _ => simp [schedStmt, toTrace, Schedule.bodyFitsPeriod]
  | condFrame _ _ => simp [schedStmt, toTrace, Schedule.bodyFitsPeriod]

/-! ### Lemmas the induction needs.  All about `bodyFitsPeriod`, reused rather than re-derived. -/

/-- `bodyFitsPeriod` distributes over concatenation — it is a `List.all`. -/
theorem fits_append (a b : VM.Trace) (Δ : Nat) :
    Schedule.bodyFitsPeriod (a ++ b) Δ
      = (Schedule.bodyFitsPeriod a Δ && Schedule.bodyFitsPeriod b Δ) := by
  simp [Schedule.bodyFitsPeriod, List.all_append]

/-- A trace that fits `Δ` fits anything larger. -/
theorem fits_mono (t : VM.Trace) (Δ Δ' : Nat) (h : Δ ≤ Δ')
    (hf : Schedule.bodyFitsPeriod t Δ = true) : Schedule.bodyFitsPeriod t Δ' = true := by
  simp only [Schedule.bodyFitsPeriod, List.all_eq_true, decide_eq_true_eq] at hf ⊢
  exact fun o ho => Nat.le_trans (hf o ho) h

/-- Shifting a trace by `Δ₀` costs exactly `Δ₀` of the budget. -/
theorem fits_shift (t : VM.Trace) (Δ₀ Δ : Nat)
    (hf : Schedule.bodyFitsPeriod t Δ = true) :
    Schedule.bodyFitsPeriod (VM.shift Δ₀ t) (Δ₀ + Δ) = true := by
  induction t with
  | nil => simp [VM.shift, Schedule.bodyFitsPeriod]
  | cons o os ih =>
      simp only [Schedule.bodyFitsPeriod, List.all_eq_true, decide_eq_true_eq] at hf ⊢
      intro x hx
      simp only [VM.shift, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have := hf o (by simp)
        simp only []
        omega
      · have hrest : ∀ y ∈ VM.shift Δ₀ os, y.start + y.dur ≤ Δ₀ + Δ := by
          have : Schedule.bodyFitsPeriod (VM.shift Δ₀ os) (Δ₀ + Δ) = true := by
            refine ih ?_
            simp only [Schedule.bodyFitsPeriod, List.all_eq_true, decide_eq_true_eq]
            exact fun y hy => hf y (by simp [hy])
          simpa [Schedule.bodyFitsPeriod, List.all_eq_true, decide_eq_true_eq] using this
        exact hrest x hx

/-- No loop binder in `prog` captures a variable of `t`.

⚠ THIS IS A REAL PRECONDITION, NOT A PROOF CONVENIENCE.  `shift t (.forRange v lo hi p body)` pushes
`t` UNDER the binder `v` (`shift`'s `forRange` arm rewrites the body).  If `t` mentions `v`, the
occurrence is CAPTURED and the shift means something different inside than outside — so
`toTrace_shift` below is FALSE without this, and a version stated without it would be a theorem
about programs that do not arise rather than about the compiler.

Reuses `vFree` and `eval_vFree` from §1b rather than introducing a second notion of freshness. -/
def noCapture (t : IdxExpr) : SysProg → Prop
  | .skip => True
  | .op _ => True
  | .seq a b => noCapture t a ∧ noCapture t b
  | .forRange v _ _ _ body => vFree v t ∧ noCapture t body
  -- ★ A CALL BINDS NOTHING AT THE CALL SITE — its formals are bound INSIDE the gadget, which this
  --   node does not carry — so there is no variable here for `t` to be captured by.
  | .call _ _ _ => True

/-- `toTrace` commutes with the compiler's `shift`, given no capture. -/
theorem toTrace_shift (d : Nat) (t : IdxExpr) :
    ∀ (prog : SysProg) (env : String → Nat), noCapture t prog →
      toTrace d (shift t prog) env = VM.shift (t.eval env) (toTrace d prog env) := by
  intro prog
  induction prog with
  | skip => intro env _; simp [shift, toTrace, VM.shift]
  | op o => intro env _; simp [shift, toTrace, VM.shift, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, Nat.add_comm]
  -- ⚠ TRUE BY BOTH SIDES BEING EMPTY, WHICH IS THE VACUITY `toTrace`'s own `.call` arm names.  An
  --   unresolved call contributes no intervals, so shifting it commutes with `toTrace` for the
  --   uninteresting reason.  `sched` emits no calls; a caller must `resolve` first.
  | call nm args at' => intro env _; simp [shift, toTrace, VM.shift]
  | seq a b iha ihb =>
      intro env hc
      simp only [shift, toTrace, iha env hc.1, ihb env hc.2]
      induction toTrace d a env with
      | nil => simp [VM.shift]
      | cons x xs ih => simp [VM.shift, ih]
  | forRange v lo hi per body ih =>
      intro env hc
      simp only [shift, toTrace]
      have hev : ∀ i, t.eval (upd env v i) = t.eval env := fun i => eval_vFree v i env t hc.1
      have hbody : ∀ i, toTrace d (shift t body) (upd env v i)
          = VM.shift (t.eval env) (toTrace d body (upd env v i)) := by
        intro i; rw [ih (upd env v i) hc.2, hev i]
      simp only [hbody]
      -- the two shifts commute, so pulling `t` out of every trip is pulling it out of the flatten
      generalize hi.eval env - lo.eval env = n
      induction n with
      | zero => simp [VM.shift]
      | succ k ihk =>
          simp only [List.range_succ, List.map_append, List.flatten_append, List.map_cons,
                     List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, ihk]
          have hcomm : ∀ (u : VM.Trace) (x y : Nat),
              VM.shift x (VM.shift y u) = VM.shift y (VM.shift x u) := by
            intro u x y
            induction u with
            | nil => simp [VM.shift]
            | cons z zs ihz => simp [VM.shift, ihz]; omega
          have happ : ∀ (u w : VM.Trace) (x : Nat),
              VM.shift x (u ++ w) = VM.shift x u ++ VM.shift x w := by
            intro u w x
            induction u with
            | nil => simp [VM.shift]
            | cons z zs ihz => simp [VM.shift, ihz]
          rw [happ, hcomm]

/-- The list induction behind the loop case: `n` trips, trip `k` placed at `(base + k) · P`, each
body fitting `P`, all inside `cap` whenever every trip's own end does. -/
theorem trips_fit (d : Nat) (env : String → Nat) (v : String) (bodyP : SysProg)
    (P base cap : Nat)
    (hfit : ∀ i, Schedule.bodyFitsPeriod (toTrace d bodyP (upd env v i)) P = true) :
    ∀ n : Nat, (∀ k, k < n → (base + k) * P + P ≤ cap) →
      Schedule.bodyFitsPeriod
        (((List.range n).map (fun k =>
            VM.shift ((base + k) * P) (toTrace d bodyP (upd env v (base + k))))).flatten) cap
        = true := by
  intro n
  induction n with
  | zero => intro _; simp [Schedule.bodyFitsPeriod]
  | succ m ihm =>
      intro hcap
      simp only [List.range_succ, List.map_append, List.flatten_append, List.map_cons,
                 List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
                 fits_append, Bool.and_eq_true]
      refine ⟨ihm (fun k hk => hcap k (by omega)), ?_⟩
      exact fits_mono _ _ _ (hcap m (by omega))
        (fits_shift (toTrace d bodyP (upd env v (base + m))) ((base + m) * P) P (hfit _))

/-- **★★ THE LOOP CASE: EVERY TRIP OF A COMPILED `forRange` FITS THE LOOP'S OWN EXTENT.**

The nested case, reduced to one hypothesis — *the body fits the period at every binding of the loop
variable* — which is exactly what `sched_period_dominates` is for.  No trip spills past
`hi · period`, whatever the body is, however deeply nested, and for every `lo`.

⚠ THE `lo` IS WHY THIS IS `hi · P` AND NOT `(hi − lo) · P`.  Trip offsets are ABSOLUTE (`i · P`, as
the VM expands them), so a loop over `lo ..< hi` reaches `(hi−1)·P + P = hi·P`.  Writing `(hi−lo)·P`
— which `spanE` did until this was stated — under-counts by `lo · P`, and a `seq` after such a loop
was shifted INTO it.  Measured on the VM: `for i in 2 ..< 5 every 100cy` has extent 401 against
`(hi−lo)·P` = 300.  Latent in `shorI`, whose every loop starts at 0; found by fixing the spec
BEFORE attempting the proof, not by the proof failing. -/
theorem forRange_trace_fits (d : Nat) (env : String → Nat) (v : String) (lo hi : IdxExpr)
    (per : SysProg.Time) (bodyP : SysProg) (P : Nat) (hP : per.value.eval env = P)
    (hfit : ∀ i, Schedule.bodyFitsPeriod (toTrace d bodyP (upd env v i)) P = true) :
    Schedule.bodyFitsPeriod
      (toTrace d (.forRange v lo hi per bodyP) env) (hi.eval env * P) = true := by
  simp only [toTrace, hP]
  refine trips_fit d env v bodyP P (lo.eval env) _ hfit _ ?_
  intro k hk
  have : lo.eval env + k + 1 ≤ hi.eval env := by omega
  calc (lo.eval env + k) * P + P = (lo.eval env + k + 1) * P := by ring
    _ ≤ hi.eval env * P := Nat.mul_le_mul_right _ this

/-- **★★★ NO OPERATION OF ONE TRIP CONFLICTS WITH ANY OPERATION OF THE NEXT — ON THE COMPILED
OBJECT, BY COMPOSITION RATHER THAN BY ARGUMENT.**

This is what the seam was missing.  `body_fits_no_cross_trip_conflict` was a theorem about an
abstract `Trace`; `sched` emits a `SysProg`; nothing joined them.  Now `toTrace` denotes the
compiled body, `compiled_stmt_fits_period` discharges that theorem's hypothesis from
`schedStmt_ops_fit_span`, and the conclusion lands on the object the compiler actually produces —
for every source statement, every binding, and every `d react F`, with no side condition.

⚠ SCOPE, STATED: a statement body.  A nested `forRange` body needs `toTrace`'s loop arm, which is
deliberately `[]` rather than a guess, and `Machine.durations` versus `opHold` remains seam 2. -/
theorem compiled_body_no_cross_trip_conflict (d react F : Nat) (env : String → Nat) (s : QecStmtS) :
    ∀ a ∈ toTrace d (schedStmt d react F s) env,
      ∀ b ∈ VM.shift (stmtSpan d react F s) (toTrace d (schedStmt d react F s) env),
        VM.conflict a b = false :=
  Schedule.body_fits_no_cross_trip_conflict _ _ (compiled_stmt_fits_period d react F env s)

/-- **★★ AT THE TOP LEVEL THE TWO SPANS COINCIDE** — so the A5 repair moves nothing that was ever
emitted, and the shipped listing is byte-identical.

`spanCapAll [(v, hi)] = spanCapCore v hi` by definition, so `emitSpan [] = spanE` everywhere.  The
two differ only under a non-empty context, which is exactly the case that was wrong. -/
theorem emitSpan_nil (d react F : Nat) :
    ∀ p : QecProgS, emitSpan d react F [] p = spanE d react F p := by
  intro p
  induction p with
  | skip => rfl
  | stmt s => rfl
  | seq a b iha ihb => simp only [emitSpan, spanE, iha, ihb]
  | forRange v lo hi body _ => rfl

/-- **THE SCHEDULER.**  Structure-preserving; every period is DERIVED, and capped over the whole
enclosing loop context so that it is a constant of the parameters. -/
def sched (d react F : Nat) (p : QecProgS) : SysProg := schedIn d react F [] p

/-! ### The data register's one-time initialisation.

⚠ WHY THIS IS A SEPARATE WRAPPER AND NOT PART OF `sched`.  Two kinds of wire appear in `shorI`:
the MAGIC band (`mw k`), which is a true ancilla — consumed by a teleportation and re-prepared for
the next block that uses it — and the DATA bands (`xw`, `yw`, `ww`), which hold the computation and
are prepared ONCE.  The recycling reset belongs inside the block; the data reset belongs at the
front of the program, and emitting it per block would say the schedule re-prepares its own register
mid-computation, which would destroy the state it is carrying.

`sched` is compositional over statements and has no notion of a register width, so the prologue
cannot come from inside it.  Wrapping is ADDITIVE: `sched` and every theorem about it are unchanged,
and `schedInit` is what a listing is emitted from. -/

/-- Allocate the `W` data wires, one per trip.  Each `allocAncilla` names ONE wire, which is the
arity `opHold` is keyed to. -/
def initPrologue (d : Nat) (W : IdxExpr) : SysProg :=
  .forRange "z" (.lit 0) W ⟨.lit (allocHold d 1), .us⟩
    (.op { kind := (.requestAncilla (.lit 1)), qubits := [Site.patchAt (.var "z")],
            startAt := ⟨.lit 0, .us⟩ })

/-- Cycles the prologue occupies: `W` resets of one wire each. -/
def initSpan (d : Nat) (W : IdxExpr) : IdxExpr := .mul W (.lit (allocHold d 1))

/-- **THE COMPILED PROGRAM, WITH ITS DATA REGISTER INITIALISED.**  `W` is the data-band width —
`ShorIndexed.mBase = R + T + A`, the first index of the magic band. -/
def schedInit (d react F : Nat) (W : IdxExpr) (p : QecProgS) : SysProg :=
  .seq (initPrologue d W) (shift (initSpan d W) (sched d react F p))


/-! ## §3. ★★ THE COMPILER PRESERVES THE MAGIC COUNT. -/

/-- Pointwise-equal summands sum equally.  Not in `Resource`; proved here once and used twice. -/
theorem sumOver_congr (f g : Nat → Nat) (h : ∀ i, f i = g i) :
    ∀ (n start : Nat), Resource.sumOver start n f = Resource.sumOver start n g := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih => intro start; simp only [Resource.sumOver, h start, ih]

/-- Shifting moves operations in time and creates none.

⚠ The induction GENERALISES the environment: a loop body is counted at `upd env v i`, not at `env`,
so a proof that fixes `env` before the induction cannot close the `forRange` case. -/
theorem progSyscalls_shift (t : IdxExpr) :
    ∀ (p : SysProg) (env : String → Nat),
      SysProg.progSyscalls env (shift t p) = SysProg.progSyscalls env p := by
  intro p
  induction p with
  | skip => intro _; rfl
  | op o => intro _; rfl
  | seq a b iha ihb => intro env; simp only [shift, SysProg.progSyscalls, iha, ihb]
  -- ⚠ Both sides are `0` — an unresolved call draws nothing, so shifting one preserves a figure
  --   that was never about the callee.  `SysProg.hasCall` is what makes that visible.
  | call nm args at' => intro _; rfl
  | forRange v lo hi per body ih =>
      intro env
      simp only [shift, SysProg.progSyscalls]
      exact sumOver_congr _ _ (fun i => ih (upd env v i)) _ _

/-- **★★ ONE STATEMENT DRAWS WHAT IT SAYS IT DRAWS.** -/
theorem schedStmt_syscalls (env : String → Nat) (d react F : Nat) (s : QecStmtS) :
    SysProg.progSyscalls env (schedStmt d react F s) = stmtDraws s := by
  cases s <;> rfl

/-- **★★★ THE SCHEDULE DRAWS EXACTLY THE SOURCE'S MAGIC STATES.**

This is the theorem the hand-written schedule never had.  It says the compiled schedule and the
source program agree on the ONE quantity every downstream figure rests on — at EVERY parameter and
by structural recursion, not because two numbers happened to match at RSA-2048. -/
theorem schedIn_draws (d react F : Nat) :
    ∀ (p : QecProgS) (ctx : List (String × IdxExpr)) (env : String → Nat),
      SysProg.progSyscalls env (schedIn d react F ctx p) = srcDraws env p := by
  intro p
  induction p with
  | skip => intro _ _; rfl
  | stmt s => intro _ env; simpa [schedIn, srcDraws] using schedStmt_syscalls env d react F s
  | seq a b iha ihb =>
      intro ctx env
      simp only [schedIn, SysProg.progSyscalls, srcDraws, progSyscalls_shift, iha, ihb]
  | forRange v lo hi body ih =>
      intro ctx env
      simp only [schedIn, SysProg.progSyscalls, srcDraws]
      exact sumOver_congr _ _ (fun i => ih _ (upd env v i)) _ _

theorem sched_draws (d react F : Nat) :
    ∀ (p : QecProgS) (env : String → Nat),
      SysProg.progSyscalls env (sched d react F p) = srcDraws env p :=
  fun p env => schedIn_draws d react F p [] env

/-! ## §4. ★★★ THE BRIDGE — the schedule and the COMPILED program agree. -/

/-- One statement draws what its lattice-surgery lowering draws.  ⚠ This is where `stmtDraws`'s
`8` is EARNED rather than asserted: `compileStmt` emits eight `tBlock`s for a `magicCCZ`, each
carrying one `|T⟩`, and if `stmtDraws` said `3` — the source layer's own figure — this would not
close. -/
theorem stmtDraws_eq (L : FormalRV.QEC.Kernel.Compile.Layout) (dE : IdxExpr) (env : String → Nat) (s : QecStmtS) :
    stmtDraws s = Resource.progMagic env (FormalRV.QEC.Kernel.Compile.compileStmt L dE s) := by
  cases s <;> rfl

/-- The source count and the compiled count are the same walk. -/
theorem srcDraws_eq (L : FormalRV.QEC.Kernel.Compile.Layout) (dE : IdxExpr) :
    ∀ (p : QecProgS) (env : String → Nat),
      srcDraws env p = Resource.progMagic env (FormalRV.QEC.Kernel.Compile.compileK L dE p) := by
  intro p
  induction p with
  | skip => intro _; rfl
  | stmt s => intro env; exact stmtDraws_eq L dE env s
  | seq a b iha ihb => intro env; simp only [srcDraws, FormalRV.QEC.Kernel.Compile.compileK,
                                             Resource.progMagic, iha, ihb]
  | forRange v lo hi body ih =>
      intro env
      simp only [srcDraws, FormalRV.QEC.Kernel.Compile.compileK, Resource.progMagic]
      exact sumOver_congr _ _ (fun i => ih (upd env v i)) _ _

/-- **★★★ THE SCHEDULE DRAWS EXACTLY WHAT THE COMPILED LATTICE-SURGERY PROGRAM DRAWS.**

∀ program, ∀ layout, ∀ distance, ∀ parameters.  The FTQ-VM's count on the printed listing and
`progMagic` on the compiled `QECProg` were previously two numbers that happened to agree at
RSA-2048 — `297 700 515 840`.  They are now the same theorem. -/
theorem sched_matches_compiled (L : FormalRV.QEC.Kernel.Compile.Layout) (d react F : Nat)
    (dE : IdxExpr) :
    ∀ (p : QecProgS) (env : String → Nat),
      SysProg.progSyscalls env (sched d react F p)
        = Resource.progMagic env (FormalRV.QEC.Kernel.Compile.compileK L dE p) := by
  intro p env
  rw [sched_draws d react F p env, srcDraws_eq L dE p env]

/-! ## §5. ★★★ THE PERIOD THE COMPILER EMITS IS BIG ENOUGH. -/

/-- What `sched` emits for a top-level loop, by definition. -/
theorem sched_forRange (d react F : Nat) (v : String) (lo hi : IdxExpr) (body : QecProgS) :
    sched d react F (.forRange v lo hi body)
      = .forRange v lo hi ⟨spanCapCore v hi (spanE d react F body), .us⟩
          (schedIn d react F [(v, hi)] body) := rfl

/-- **★★★ THE EMITTED PERIOD DOMINATES THE BODY'S SPAN AT EVERY TRIP.**

The compiler's central design claim, discharged: *a compiled schedule cannot declare a period the
body does not fit in.*  Two trips of the same loop are therefore never closer than the body is
long, which is precisely the hypothesis `Schedule.body_fits_no_cross_trip_conflict` needs.

⚠ THIS WAS THE GAP.  `spanCapCore_sound` was proved and had ZERO consumers — the bound existed,
nothing connected it to the object `sched` produces.  A lemma nobody uses is not a guarantee, and
this is the theorem that makes it one.

⚠ SCOPE, stated rather than implied.  This is the loop's OWN variable, which is the one whose trips
the period must separate.  Inside a nest, `schedIn` caps over the enclosing context as well
(`spanCapAll`), which only makes the period LARGER — additional conservatism, not additional
strength, and not claimed here. -/
theorem sched_period_dominates (d react F : Nat) (v : String) (lo hi : IdxExpr) (body : QecProgS)
    (env : String → Nat) (i : Nat) (hle : i ≤ hi.eval env)
    (hok : powOK v (spanE d react F body)) :
    (spanE d react F body).eval (upd env v i)
      ≤ (spanCapCore v hi (spanE d react F body)).eval env :=
  spanCapCore_sound v hi env i hle _ hok

/-- **★★ AND THE PERIOD IS THE ONE THAT WAS PROVED ABOUT** — the bound above is stated over the
very expression `sched` puts in the loop's `period` field, not over a reconstruction of it. -/
theorem sched_period_is_the_bound (d react F : Nat) (v : String) (lo hi : IdxExpr)
    (body : QecProgS) :
    (sched d react F (.forRange v lo hi body)).periodOf
      = some ⟨spanCapCore v hi (spanE d react F body), .us⟩ := rfl

/-! ## §6. THE GATE. -/

#verify_clean eval_vFree
#verify_clean spanCapCore_sound
#verify_clean sumOver_congr
#verify_clean progSyscalls_shift
#verify_clean schedStmt_syscalls
#verify_clean schedIn_draws
#verify_clean sched_draws
#verify_clean stmtDraws_eq
#verify_clean srcDraws_eq
#verify_clean sched_matches_compiled
#verify_clean sched_forRange
#verify_clean sched_period_dominates
#verify_clean sched_period_is_the_bound
#verify_clean emitSpan_nil
#verify_clean schedStmt_ops_fit_span
#verify_clean magicCCZ_ops_end_at
#verify_clean spanCapAll_lit
#verify_clean trip_fits
#verify_clean sched_forRange_stmt_trip_fits
#verify_clean compiled_stmt_fits_period
#verify_clean opHold_pos
#verify_clean upd_self
#verify_clean spanCapCore_vFree
#verify_clean spanCapCore_powOK
#verify_clean spanCapAll_sound
#verify_clean shor_contexts_satisfy_spanCapAll_hypotheses
#verify_clean fits_append
#verify_clean fits_mono
#verify_clean fits_shift
#verify_clean toTrace_shift
#verify_clean trips_fit
#verify_clean forRange_trace_fits
#verify_clean compiled_body_no_cross_trip_conflict

end FormalRV.System.Compile
