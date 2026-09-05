import FormalRV.Descent.CoherentPPM
import FormalRV.PauliRotation.Compiler.ToPPM.Induction
import FormalRV.Verifier.ProofGate

/-!
# ★★★★★★ THE LOOP RULE — a trip count, never an unrolling

## The gap this closes

Every matrix-level theorem in the PPM lane is about a `PPMProg` — a FLAT list of ground statements.
The route from a `.qppm` to that list (`QParamPPMAST.events`) UNROLLS a `forRange`, so a proof
phrased against the flat list is a proof about one fully expanded program at one concrete parameter
point.  That is exactly the property the layer exists to avoid: the emitter keeps `forRange` as a
NODE precisely so a proof need not see inside it.

This file supplies the rule that lets a proof stay at the node:

  §2  **THE LOOP RULE** — a loop's matrix is the ordered product of its trips' matrices, with the
      trip count a VARIABLE.  Discharged by the body's theorem quantified over the trip index; the
      loop is never expanded.

⚠ WHAT THIS FILE DOES NOT CLAIM.  `QParamPPMAST.events` still unrolls when it ELABORATES — that is
the emitter's business and it is unchanged.  What is proved here is that the resulting flat list
FACTORS back through the node, so the proof effort is O(1) in the trip count rather than O(n).
§1 is the bridge that makes the factoring available.
-/

namespace FormalRV.Descent.PPMLoopCallRules

open FormalRV.QParamPPM
open FormalRV.PauliRotation
open FormalRV.Shor.Program.GateLang
open FormalRV.PPM.Prog
open Matrix

set_option autoImplicit false

/-! ## §1. THE BRIDGE — a loop node's event list IS an ordered concatenation.

The emitter writes the loop as a left fold that appends each trip's events.  Nothing can be proved
about that fold by induction on the trip count directly, because the accumulator changes shape.
`concatUpto` is the same list written as a recursion whose LAST trip is outermost, which is the
shape `progDenote_append'` consumes. -/

/-- The ordered concatenation of the first `n` trips, last trip outermost. -/
def concatUpto {α : Type _} (f : Nat → List α) : Nat → List α
  | 0     => []
  | n + 1 => concatUpto f n ++ f n

theorem concatUpto_succ {α : Type _} (f : Nat → List α) (n : Nat) :
    concatUpto f (n + 1) = concatUpto f n ++ f n := rfl

/-- ★ The emitter's left fold is that concatenation.  `init` is kept general so the induction goes
through; the emitter itself starts from the empty accumulator. -/
theorem foldl_append_eq_concatUpto {α : Type _} (f : Nat → List α) :
    ∀ (n : Nat) (init : List α),
      (List.range n).foldl (fun acc k => acc ++ f k) init = init ++ concatUpto f n := by
  intro n
  induction n with
  | zero => intro init; simp [concatUpto]
  | succ n ih =>
      intro init
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih, concatUpto_succ, List.append_assoc]

/-- ★★ **THE LOOP NODE'S EVENTS FACTOR THROUGH ITS TRIPS.**  The right-hand side names the body ONCE,
under a bound trip index `k`; the trip count is left as the expression the program wrote.  Everything
downstream reads the loop through this equation rather than through the fold. -/
theorem events_forRange (env : VarEnv) (aenv : ArrEnv) (off ancBase : Nat)
    (v : String) (lo hi : GExpr) (b : QParamPPMAST) :
    QParamPPMAST.events env aenv off ancBase (.forRange v lo hi b)
      = concatUpto
          (fun k => QParamPPMAST.events ((v, lo.eval env aenv + k) :: env) aenv off ancBase b)
          (hi.eval env aenv - lo.eval env aenv) := by
  show (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          acc ++ QParamPPMAST.events ((v, lo.eval env aenv + k) :: env) aenv off ancBase b) []
      = _
  rw [foldl_append_eq_concatUpto, List.nil_append]

/-! ## §2. ★★★★★★ **THE LOOP RULE AT THE MATRIX LEVEL.**

`loopMat` is the ordered product of the trips' denotations — trip `n` applied LAST, matching the
program order in which `concatUpto` lays them down.  The trace each trip runs against is the ambient
trace advanced by the classical width of everything before it, which is what `cwidthUpto` counts. -/

/-- The classical width consumed by the first `n` trips. -/
def cwidthUpto (f : Nat → PPMProg) : Nat → Nat
  | 0     => 0
  | n + 1 => cwidthUpto f n + PPMProg.cwidth (f n)

theorem cwidth_concatUpto (f : Nat → PPMProg) :
    ∀ n, PPMProg.cwidth (concatUpto f n) = cwidthUpto f n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [concatUpto_succ, PPMProg.cwidth_append, ih]; rfl

/-- The ordered product of the trips' matrices. -/
noncomputable def loopMat (d : Nat) (ω : Nat → Bool) (outs : List Bool) (f : Nat → PPMProg) :
    Nat → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ
  | 0     => 1
  | n + 1 =>
      progDenote d ω (extendTrace ω outs (cwidthUpto f n)) (f n) * loopMat d ω outs f n

/-- ★★★★★★ **THE LOOP RULE.**  The denotation of `n` trips is the ordered product of the trips'
denotations.  `n` is a VARIABLE: the statement is proved once, for every trip count at once, and no
instance of it ever expands a loop. -/
theorem progDenote_concatUpto (d : Nat) (ω : Nat → Bool) (f : Nat → PPMProg) :
    ∀ (n : Nat) (outs : List Bool),
      progDenote d ω outs (concatUpto f n) = loopMat d ω outs f n := by
  intro n
  induction n with
  | zero => intro outs; rfl
  | succ n ih =>
      intro outs
      rw [concatUpto_succ, progDenote_append', cwidth_concatUpto, ih]
      rfl

/-! ## §2b. **CITING THE BODY'S THEOREM.**  This is the form a caller uses: supply ONE fact about the
body, quantified over the trip index, and receive the loop.  The obligation does not grow with the
trip count. -/

/-- The ordered product of an abstract family — the shape a body theorem delivers. -/
noncomputable def prodDown {d : Nat} (M : Nat → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    Nat → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ
  | 0     => 1
  | n + 1 => M n * prodDown M n

/-- ★★★★★ **THE BODY'S THEOREM TIMES THE TRIP COUNT.**  `hbody` is one hypothesis about the loop
BODY, universally quantified over the trip index; the conclusion is about the whole loop at an
arbitrary trip count.  Nothing here unrolls: `n` never becomes a numeral. -/
theorem loopMat_of_body (d : Nat) (ω : Nat → Bool) (outs : List Bool) (f : Nat → PPMProg)
    (M : Nat → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (hbody : ∀ k, progDenote d ω (extendTrace ω outs (cwidthUpto f k)) (f k) = M k) :
    ∀ n, loopMat d ω outs f n = prodDown M n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [loopMat, hbody n, ih, prodDown]

/-- ★★★★★★ **THE RULE AS A CALLER USES IT.**  `hIsTripConcat` says the loop's ground program is its
trips laid down in order — that is what §1 establishes at the event level and what any total
event-to-program pass preserves.  `hBodyDenotes` mentions the BODY once, quantified over the trip
index.  The conclusion is about an arbitrary trip count `n`: nothing here unrolls, and `n` never
becomes a numeral.

★ WHY THIS IS STATED OVER `PPMProg` AND NOT OVER `QParamPPMAST.events`.  `events` yields a
`List Event`; the pass that turns one into a `PPMProg` is `CoherentPPM.alloc`.  Keeping the rule at
the `PPMProg` level is what makes it reusable by any route into the ground rail.

✅ THE COMPOSITION IS NO LONGER AN ASSUMPTION.  This docstring used to end "blocked on making `alloc`
total — a named, separable obligation".  `alloc` is total as of 2026-08-31, and §7 discharges the
obligation: `alloc_concatUpto` proves the loop's ground program IS its trips' concatenation, so
`hIsTripConcat` is now computed rather than assumed. -/
theorem progDenote_loop_of_body (d : Nat) (ω : Nat → Bool) (outs : List Bool)
    (prog : PPMProg) (f : Nat → PPMProg) (n : Nat)
    (M : Nat → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (hIsTripConcat : prog = concatUpto f n)
    (hBodyDenotes : ∀ k, progDenote d ω (extendTrace ω outs (cwidthUpto f k)) (f k) = M k) :
    progDenote d ω outs prog = prodDown M n := by
  rw [hIsTripConcat, progDenote_concatUpto, loopMat_of_body d ω outs f M hBodyDenotes]

/-! ## §4. ★★★★★★ **THE CALL RULE** — a caller cites the callee, at the offset it was placed.

`eventsInAt` reaches a callee through `eventsStep`'s `recCall` parameter, so a `.call` node's
elaboration is *by construction* the callee's own elaboration — at one less unit of call fuel, in
the caller's variable environment, with the parameters substituted, and at the offset the placement
map names.  The three theorems below say exactly that, one per placement form the emitter accepts.

★ WHY THIS IS THE "DO NOT INLINE" RULE.  A caller discharges a `.call` by rewriting with one of
these and then citing whatever theorem the CALLEE already has about its own body.  The callee's body
never appears in the caller's proof term as a syntactic expansion; it appears as a name applied to a
shifted offset.  That is the encapsulation discipline the layer is for. -/

/-- ★★★ **A CALL PLACED BY `id()` IS THE CALLEE AT THE SAME OFFSET.** -/
theorem eventsInAt_call_id (genv : PPMGadgetEnv) (ancBase fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (off : Nat) (nm : String) (as : List GExpr) (g : PPMGadget)
    (hFindsCallee : genv.find? (fun g => g.name == nm) = some g) :
    QParamPPMAST.eventsInAt genv ancBase (fuel + 1) env aenv off (.call nm as (.gen (.var idxVar)))
      = QParamPPMAST.eventsInAt genv ancBase fuel env aenv off
          (QParamPPMAST.substE (g.params.zip as) g.body) := by
  show QParamPPMAST.eventsStep genv (QParamPPMAST.eventsInAt genv ancBase fuel) env aenv off ancBase
        (.call nm as (.gen (.var idxVar))) = _
  rw [QParamPPMAST.eventsStep, hFindsCallee]
  simp

/-- ★★★★★★ **A CALL PLACED BY `shift(e)` IS THE CALLEE AT `off + e`.**  This is the framing rule:
the placement enters the conclusion as an OFFSET on the callee's own elaboration, so a theorem about
the callee at an arbitrary offset discharges every site that calls it. -/
theorem eventsInAt_call_shift (genv : PPMGadgetEnv) (ancBase fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (off : Nat) (nm : String) (as : List GExpr) (e : GExpr) (g : PPMGadget)
    (hFindsCallee : genv.find? (fun g => g.name == nm) = some g) :
    QParamPPMAST.eventsInAt genv ancBase (fuel + 1) env aenv off
        (.call nm as (.gen (.add (.var idxVar) e)))
      = QParamPPMAST.eventsInAt genv ancBase fuel env aenv (off + e.eval env aenv)
          (QParamPPMAST.substE (g.params.zip as) g.body) := by
  show QParamPPMAST.eventsStep genv (QParamPPMAST.eventsInAt genv ancBase fuel) env aenv off ancBase
        (.call nm as (.gen (.add (.var idxVar) e))) = _
  rw [QParamPPMAST.eventsStep, hFindsCallee]
  simp

/-- ★★★ **THE OTHER ASSOCIATION OF `shift`** — `e + #i` places identically to `#i + e`.

⚠⚠ **`hShiftIsNotAVariable` IS NOT BOOKKEEPING — WITHOUT IT THE STATEMENT IS FALSE.**  The emitter
matches `.gen (.add (.var v) e)` BEFORE `.gen (.add e (.var v))`, so when `e` is itself a variable
`.var w` the FIRST arm fires, binds `v := w`, and its guard `w == idxVar` FAILS — the call elaborates
to `[]`, not to the callee.  My first version of this theorem asked only for `e ≠ .var idxVar` and
was refuted by exactly that case.  Ruling out every variable is what makes the second arm reachable. -/
theorem eventsInAt_call_shift_comm (genv : PPMGadgetEnv) (ancBase fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (off : Nat) (nm : String) (as : List GExpr) (e : GExpr) (g : PPMGadget)
    (hShiftIsNotAVariable : ∀ w, e ≠ .var w)
    (hFindsCallee : genv.find? (fun g => g.name == nm) = some g) :
    QParamPPMAST.eventsInAt genv ancBase (fuel + 1) env aenv off
        (.call nm as (.gen (.add e (.var idxVar))))
      = QParamPPMAST.eventsInAt genv ancBase fuel env aenv (off + e.eval env aenv)
          (QParamPPMAST.substE (g.params.zip as) g.body) := by
  show QParamPPMAST.eventsStep genv (QParamPPMAST.eventsInAt genv ancBase fuel) env aenv off ancBase
        (.call nm as (.gen (.add e (.var idxVar)))) = _
  rw [QParamPPMAST.eventsStep, hFindsCallee]
  cases e <;> simp_all

/-- ⚠ **AN UNRESOLVED CALL ELABORATES TO NOTHING** — stated so the silence is a theorem rather than a
surprise.  A caller citing the rules above must supply `hFindsCallee`; without it there is no
obligation to discharge because there is no gadget. -/
theorem eventsInAt_call_unresolved (genv : PPMGadgetEnv) (ancBase fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (off : Nat) (nm : String) (as : List GExpr) (m : MapExpr)
    (hNoSuchCallee : genv.find? (fun g => g.name == nm) = none) :
    QParamPPMAST.eventsInAt genv ancBase (fuel + 1) env aenv off (.call nm as m) = [] := by
  show QParamPPMAST.eventsStep genv (QParamPPMAST.eventsInAt genv ancBase fuel) env aenv off ancBase
        (.call nm as m) = _
  rw [QParamPPMAST.eventsStep, hNoSuchCallee]

/-! ## §5. **COMPOSITION** — the two remaining structural nodes, so a whole body factors.

With §2 (loops), §4 (calls) and these two, every composite node of the elaboration has a rule that
names its children and nothing else. -/

/-- Sequencing: the events of `p ⨾ q` are the events of `p` then of `q`, at the same offset. -/
theorem eventsInAt_app (genv : PPMGadgetEnv) (ancBase fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (off : Nat) (p q : QParamPPMAST) :
    QParamPPMAST.eventsInAt genv ancBase (fuel + 1) env aenv off (.app p q)
      = QParamPPMAST.eventsInAt genv ancBase (fuel + 1) env aenv off p
        ++ QParamPPMAST.eventsInAt genv ancBase (fuel + 1) env aenv off q := rfl

/-- Placement: an `embed` shifts the offset and nothing else. -/
theorem eventsInAt_embed (genv : PPMGadgetEnv) (ancBase fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (off : Nat) (o : GExpr) (b : QParamPPMAST) :
    QParamPPMAST.eventsInAt genv ancBase (fuel + 1) env aenv off (.embed o b)
      = QParamPPMAST.eventsInAt genv ancBase (fuel + 1) env aenv (off + o.eval env aenv) b := rfl

/-! ## §6. ⚠ ANTI-VACUITY for the call rule. -/

/-- ★ THE CALL RULE IS NOT VACUOUS — a gadget environment really can resolve a name, and the rule
really does move the offset.  Here a one-statement callee placed at `shift(5)` from offset 3 lands
its measurement on wire 8, which is what a caller would have to prove by hand otherwise.

⚠ `rfl`, NOT `decide`: `Event` derives `Repr` only, so there is no `DecidableEq` to decide with.
That this reduces at all is the payoff of keeping both halves of the elaboration STRUCTURAL. -/
theorem call_rule_moves_the_offset :
    QParamPPMAST.eventsInAt [⟨"g", [], .meas (.lit 0) (.lit 0)⟩] 64 2 [] [] 3
        (.call "g" [] (.gen (.add (.var idxVar) (.lit 5))))
      = [Event.meas 8 0] := rfl

/-! ## §3. ⚠ ANTI-VACUITY — the rule is about something, and it says something. -/

/-- The loop rule is not the empty statement: a two-trip loop really is a product of two DIFFERENT
factors, at two DIFFERENT traces, in program order (trip 0 innermost). -/
theorem loopMat_two (d : Nat) (ω : Nat → Bool) (outs : List Bool) (f : Nat → PPMProg) :
    loopMat d ω outs f 2
      = progDenote d ω (extendTrace ω outs (cwidthUpto f 1)) (f 1)
        * (progDenote d ω (extendTrace ω outs (cwidthUpto f 0)) (f 0) * 1) := rfl

/-- ★ ORDER IS LOAD-BEARING — `prodDown` is not a commutative product; trip `n` is applied last. -/
theorem prodDown_two {d : Nat} (M : Nat → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    prodDown M 2 = M 1 * (M 0 * 1) := rfl

/-- ★ THE BRIDGE IS NOT A TAUTOLOGY — a three-trip loop's events really are the three trips' events,
concatenated in program order. -/
theorem concatUpto_three {α : Type _} (f : Nat → List α) :
    concatUpto f 3 = f 0 ++ f 1 ++ f 2 := by
  show (([] ++ f 0) ++ f 1) ++ f 2 = _
  rw [List.nil_append]

#verify_clean foldl_append_eq_concatUpto
#verify_clean events_forRange
#verify_clean cwidth_concatUpto
#verify_clean progDenote_concatUpto
#verify_clean loopMat_of_body
#verify_clean progDenote_loop_of_body
#verify_clean loopMat_two
#verify_clean prodDown_two
#verify_clean concatUpto_three
#verify_clean eventsInAt_call_id
#verify_clean eventsInAt_call_shift
#verify_clean eventsInAt_call_shift_comm
#verify_clean eventsInAt_call_unresolved
#verify_clean eventsInAt_app
#verify_clean eventsInAt_embed
#verify_clean call_rule_moves_the_offset

/-! ## §7. ★★★★★★ **THE GAP §2's DOCSTRING NAMED IS CLOSED.**

§2 said, of `progDenote_loop_of_body`:

> ⚠ WHY THIS IS STATED OVER `PPMProg` AND NOT OVER `QParamPPMAST.events`.  `events` yields a
> `List Event`; the pass that turns one into a `PPMProg` is `CoherentPPM.alloc`, which is `partial`
> and therefore has no equations to reason from.  Composing §1 with this rule end to end is blocked
> on making `alloc` total — a named, separable obligation, not a hidden one.

`alloc` is total as of 2026-08-31, and it never needed to be `partial`: the recursion into a
`cond`'s body goes through `Event`'s nested `List Event`, which Lean accepts structurally and which
still reduces in the kernel.  So the obligation is dischargeable, and this section discharges it. -/

/-- ★★★ **ALLOCATION DISTRIBUTES OVER CONCATENATION**, threading the allocator state.  This is the
equation that was unavailable while `alloc` was `partial`, and it is what lets §1's event-level loop
factoring reach §2's matrix-level rule. -/
theorem alloc_append (flag : Nat) :
    ∀ (a b : List Event) (st : Alloc),
      alloc flag st (a ++ b)
        = ((alloc flag st a).1 ++ (alloc flag (alloc flag st a).2 b).1,
           (alloc flag (alloc flag st a).2 b).2) := by
  intro a
  induction a with
  | nil => intro b st; simp [alloc]
  | cons e a IH =>
      intro b st
      cases e with
      | rot r     => simp [alloc, IH, List.append_assoc]
      | meas q c  => simp [alloc, IH, List.append_assoc]
      | measP P c => simp [alloc, IH, List.append_assoc]
      | frameP P  => simp [alloc, IH, List.append_assoc]
      | cond c body =>
          simp only [List.cons_append, alloc]
          cases hf : st.cmap.find? (fun p => p.1 == c) with
          | none => simp only [hf]; exact IH b st
          | some pr => simp [hf, IH, List.append_assoc]

/-- The allocator state after the first `n` trips of a loop. -/
def stAfter (flag : Nat) (g : Nat → List Event) (st : Alloc) : Nat → Alloc
  | 0     => st
  | n + 1 => (alloc flag (stAfter flag g st n) (g n)).2

/-- Allocating the first `n` trips leaves the allocator exactly where `stAfter` says. -/
theorem alloc_state_concatUpto (flag : Nat) (g : Nat → List Event) (st : Alloc) :
    ∀ n, (alloc flag st (concatUpto g n)).2 = stAfter flag g st n := by
  intro n
  induction n with
  | zero => simp [concatUpto, alloc, stAfter]
  | succ n ih => rw [concatUpto_succ, alloc_append, ih]; rfl

/-- ★★★★★★ **THE LOOP RULE, END TO END.**  The ground program of an `n`-trip loop IS the ordered
concatenation of its trips' ground programs — which is exactly the `hIsTripConcat` hypothesis
`progDenote_loop_of_body` takes, so a caller now discharges it by computation rather than by
assumption.  `n` stays a variable throughout: nothing unrolls. -/
theorem alloc_concatUpto (flag : Nat) (g : Nat → List Event) (st : Alloc) :
    ∀ n, (alloc flag st (concatUpto g n)).1
        = concatUpto (fun k => (alloc flag (stAfter flag g st k) (g k)).1) n := by
  intro n
  induction n with
  | zero => simp [concatUpto, alloc]
  | succ n ih =>
      rw [concatUpto_succ, alloc_append, concatUpto_succ, ih, alloc_state_concatUpto]

/-- ⚠ ANTI-VACUITY — allocation really does THREAD state, so the second block of an append is
allocated at a different allocator state from the first.  Without that this section would be about
a constant. -/
theorem alloc_threads_state (flag : Nat) (st : Alloc) (P : PauliProduct) (c : Nat) :
    (alloc flag st [Event.measP P c]).2.slot = st.slot + 1 := by
  simp [alloc]

#verify_clean alloc_append
#verify_clean alloc_state_concatUpto
#verify_clean alloc_concatUpto
#verify_clean alloc_threads_state

end FormalRV.Descent.PPMLoopCallRules
