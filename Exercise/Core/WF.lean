/-
  Exercise.Core.WF — THE WELL-FORMEDNESS PAYOFF: the three wire conditions, MADE REAL.
  ═══════════════════════════════════════════════════════════════════════════════════════════════
  `LANGUAGE.md` §3 claims a table:

    | condition        | today                          | with widths + maps      |
    | index in range   | external hypothesis            | by construction         |
    | wire disjointness| **nothing checks it**          | injectivity of the map  |
    | call arity       | `zip` truncates *silently*     | width mismatch = error  |

  Lane CORE built the surface and REPORTED the conditions as data (`Obligation`).  Reporting is not
  refusing.  This module is the ADJUDICATOR: it turns a report into a VERDICT, and it does so by
  producing, for the bad cases, a CHECKED WITNESS rather than a failure to discharge.

  ★ THE THREE-WAY SPLIT.  Every condition lands in exactly one of:
      DISCHARGED  a syntactic proof, and the `Prop` it stands for is proved (`§2`, `§4`)
      REFUTED     a witness, checked, and the `Prop` it stands for is proved FALSE (`§3`, `§4`, `§5`)
      RESIDUAL    neither — carried forward as an honest proof obligation
    A checker with only the first two lies.  A checker with only the last two is useless.  The
    ledger in `Exercise/Core/WFDemo.lean` reports all three counts on the real programs.

  ★ WHY WITNESSES.  A refusal that says "I could not discharge injectivity" is indistinguishable
    from a checker that is merely weak.  A refusal that says "local wires 0 and 1 both land on
    global wire 3" is a defect report, and `isCollision_refutes` turns it into `¬ holds`.  Every
    `refute*` function below is UNVERIFIED SEARCH producing a VERIFIED CERTIFICATE: the search may
    be as dumb as it likes, because the witness it proposes is re-checked by a `Bool` function
    whose soundness is a theorem.

  ⚠ WHAT I DO NOT CLAIM.  §2's discharge is proved against `WireInWidth` — "in EVERY environment
    where the binders respect their bounds, the wire is below the width".  Lane CORE's
    `Obligation.localWire` instead means `inRangeProp`, the nested-quantifier form.  The two agree
    when binder names are distinct and no bound mentions a binder name; I did NOT prove that
    bridge.  Refutations are given in BOTH forms (`refutesWire_sound` for mine,
    `witnessEnv_refutes` for CORE's), so no negative control depends on the missing bridge.
-/
import Exercise.Core.Elab

namespace Exercise.Core.WF

open FormalRV.Shor.Program.GateLang
open Exercise.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §1. REFUSALS — a verdict, with the message that justifies it

Lane CORE's `ElabErr` is "I cannot build a circuit".  A `Refusal` is stronger: "I built one, and
here is the checked witness that it is wrong."  Every field is data a reader can act on. -/

/-- A well-formedness REFUSAL.  Distinct from `ElabErr`: an `ElabErr` stops elaboration, a
    `Refusal` adjudicates a circuit that elaboration happily produced. -/
inductive Refusal where
  /-- Elaboration itself failed (unknown gadget, arity, fuel, …). -/
  | elabFailed (e : ElabErr)
  /-- ITEM 1.  A gadget body touches a wire outside its declared width, WITNESSED. -/
  | wireOutOfWidth (gadget : String) (wire w : GExpr) (witness : List (String × Nat))
      (value bound : Nat)
  /-- ITEM 2 ★.  Two distinct local wires of a gadget land on ONE global wire. -/
  | mapNotInjective (gadget : String) (w : GExpr) (m : MapExpr) (i j image : Nat)
  /-- ITEM 2b.  The map's image leaves the caller's width. -/
  | mapEscapes (gadget : String) (w : GExpr) (m : MapExpr) (outer : GExpr) (i image bound : Nat)
  /-- ITEM 2c.  A `ctrl` whose body touches the control wire — aliasing a gadget introduces all by
      itself, which no wire map can prevent. -/
  | selfControl (wire : String)
  /-- ITEM 3.  Gadget parameter arity — the `zip`-truncation class. -/
  | gadgetArity (caller callee : String) (expected got : Nat)
  /-- ITEM 3b.  Map parameter arity. -/
  | mapArity (caller mapName : String) (expected got : Nat)
  /-- ITEM 3c.  A `table` map does not cover the callee's width: a WIRE-arity mismatch. -/
  | mapTooNarrow (caller callee : String) (need got : Nat)
  /-- ITEM 3d.  A call names a gadget that does not exist. -/
  | unknownCallee (caller callee : String)
deriving Repr, DecidableEq

private def showBinding (xs : List (String × Nat)) : String :=
  if xs.isEmpty then "the empty binding"
  else String.intercalate ", " (xs.map (fun p => p.1 ++ " = " ++ toString p.2))

/-- **The refusal message.**  Each one names the OBJECT, the WITNESS and the CONSEQUENCE — a
    message that says only "check failed" cannot be acted on. -/
def Refusal.pretty : Refusal → String
  | .elabFailed e => "REFUSED (elaboration): " ++ e.pretty
  | .wireOutOfWidth g wire w xs v b =>
      "REFUSED (index in range): gadget `" ++ g ++ "` declares width " ++ w.pretty ++
      " but its body touches local wire " ++ wire.pretty ++ ", which is " ++ toString v ++
      " at " ++ showBinding xs ++ " — and " ++ toString v ++ " ≥ " ++ toString b ++
      ".  A gadget body may mention only local wires 0 … width-1."
  | .mapNotInjective g w m i j im =>
      "REFUSED (wire disjointness): `" ++ g ++ "[" ++ w.pretty ++ "] @ (" ++ m.pretty ++
      ")` is NOT INJECTIVE — local wires " ++ toString i ++ " and " ++ toString j ++
      " both land on global wire " ++ toString im ++
      ".  Two of the gadget's qubits would be ONE qubit."
  | .mapEscapes g w m outer i im b =>
      "REFUSED (image bound): `" ++ g ++ "[" ++ w.pretty ++ "] @ (" ++ m.pretty ++
      ")` sends local wire " ++ toString i ++ " to global wire " ++ toString im ++
      ", outside the caller's width " ++ outer.pretty ++ " = " ++ toString b ++ "."
  | .selfControl q =>
      "REFUSED (self-control): `ctrl " ++ q ++ "` over a body that touches " ++ q ++
      " — the control and a target are the same wire.  `CX q q` maps |0⟩ and |1⟩ both to |0⟩:" ++
      " it is not reversible, so the term denotes no unitary."
  | .gadgetArity c g e n =>
      "REFUSED (call arity): in `" ++ c ++ "`, gadget `" ++ g ++ "` has " ++ toString e ++
      " parameter(s) but the call supplies " ++ toString n ++
      ".  (`List.zip` would TRUNCATE and silently shift every later argument by one slot.)"
  | .mapArity c m e n =>
      "REFUSED (map arity): in `" ++ c ++ "`, map `" ++ m ++ "` has " ++ toString e ++
      " parameter(s) but the use supplies " ++ toString n ++ "."
  | .mapTooNarrow c g need got =>
      "REFUSED (wire arity): in `" ++ c ++ "`, the table map placing `" ++ g ++ "` has " ++
      toString got ++ " entries but the callee has width " ++ toString need ++
      " — local wires " ++ toString got ++ " … " ++ toString (need - 1) ++ " have nowhere to go."
  | .unknownCallee c g =>
      "REFUSED (unknown gadget): `" ++ c ++ "` calls `" ++ g ++ "`, which is not defined."

/-- Render a whole verdict. -/
def refusalReport (rs : List Refusal) : String :=
  if rs.isEmpty then "ACCEPTED (0 refusals)"
  else "REJECTED — " ++ toString rs.length ++ " refusal(s):\n" ++
       String.intercalate "\n" (rs.map (fun r => "  ✗ " ++ r.pretty))

/-! ## §2. ITEM 1 — INDEX IN RANGE, as a SYMBOLIC bound checker

`LANGUAGE.md` §3 says the index-range obligation "disappears: it is true by construction".  Lane
CORE refuted that (nothing stops `gadget g[2]: X(5)`) and discharged two shapes: a literal below a
literal width, and a bare loop binder whose bound IS the width.  On the real programs that is not
enough — `qftInv[n]`'s inner ladder runs `for t < i` under `for i < n`, so `t`'s bound is `i`, not
the width, and CORE emits a residual for every rotation in the QFT.

The condition that IS decidable is a syntactic ≤/< chain through the binder list, and this section
proves it sound.  Four ingredients, each an ordinary `Nat` fact:
  `n - m ≤ n`   `n / k ≤ n`   `n % k ≤ n`   `e ≤ a ∧ 1 ≤ b ⟹ e < a + b`
plus binder transitivity: `v < bound(v) ≤ f ⟹ v < f`. -/

/-- The bound of a binder, INNERMOST FIRST.

    ⚠ `List.find?` on the binder list finds the OUTERMOST.  That is a real defect, not a detail:
    lane CORE's `Ctx.localOK` (Elab.lean:235) does exactly that, so under `for i < 2: for i < 8:`
    it reads `i`'s bound as `2`, sees `2 = width`, and DISCHARGES a wire that reaches 7.
    `Exercise/Core/WFDemo.lean` §1c pins that unsound discharge and refutes the condition it
    discharged.  Reversing the list is the whole fix. -/
def binderBound (bs : List (String × GExpr)) (v : String) : Option GExpr :=
  (bs.reverse.find? (fun p => p.1 == v)).map (·.2)

/-- A syntactically positive expression (needed for `e < a + b`). -/
def posLit : GExpr → Bool
  | .lit k => Nat.ble 1 k
  | _      => false

/-- **`e ≤ f`, syntactically**, under the binder bounds `bs`. -/
def leSyn (bs : List (String × GExpr)) : Nat → GExpr → GExpr → Bool
  | 0, _, _ => false
  | fuel + 1, e, f =>
      (e == f)
      || (match f with
          | .add a b => leSyn bs fuel e a || leSyn bs fuel e b
          | _        => false)
      || (match e with
          | .lit k   => (match f with | .lit m => Nat.ble k m | _ => false)
          | .sub a _ => leSyn bs fuel a f
          | .div a _ => leSyn bs fuel a f
          | .mod a _ => leSyn bs fuel a f
          | .var v   => (match binderBound bs v with
                         | some b => leSyn bs fuel b f
                         | none   => false)
          | .add a b => (match f with
                         | .add c d => leSyn bs fuel a c && leSyn bs fuel b d
                         | _        => false)
          | _        => false)

/-- **`e < f`, syntactically**, under the binder bounds `bs`. -/
def ltSyn (bs : List (String × GExpr)) : Nat → GExpr → GExpr → Bool
  | 0, _, _ => false
  | fuel + 1, e, f =>
      (match f with
       | .add a b => (leSyn bs fuel e a && posLit b) || (leSyn bs fuel e b && posLit a)
       | _        => false)
      || (match e, f with
          | .lit k, .lit m => Nat.ble (k + 1) m
          | _, _           => false)
      || (match e with
          | .var v   => (match binderBound bs v with
                         | some b => leSyn bs fuel b f
                         | none   => false)
          | .sub a _ => ltSyn bs fuel a f
          | .div a _ => ltSyn bs fuel a f
          | .mod a _ => ltSyn bs fuel a f
          -- `a ≤ c ∧ b < d ⟹ a+b < c+d`.  This is the RECORD-BAND rule: `mzRecord i (n+i)` inside
          -- `for i < n` at width `n+n` needs exactly `n+i < n+n`, and it appears in every one of
          -- the five programs that writes a measurement record.
          | .add a b => (match f with
                         | .add c d => (leSyn bs fuel a c && ltSyn bs fuel b d)
                                       || (ltSyn bs fuel a c && leSyn bs fuel b d)
                         | _        => false)
          | _        => false)

/-- **Every binder in scope is below its bound.**  The hypothesis the analysis runs under. -/
def BoundsHold (env : VarEnv) (aenv : ArrEnv) (bs : List (String × GExpr)) : Prop :=
  ∀ v b, binderBound bs v = some b → (GExpr.var v).eval env aenv < b.eval env aenv

/-- **THE LOCAL-WIRE CONDITION.**  In every environment where the loop binders respect their
    bounds, the wire is inside the width.  This is what §2's discharge proves and what §3's
    refutation refutes. -/
def WireInWidth (aenv : ArrEnv) (bs : List (String × GExpr)) (wire w : GExpr) : Prop :=
  ∀ env : VarEnv, BoundsHold env aenv bs → wire.eval env aenv < w.eval env aenv

private theorem posLit_sound {b : GExpr} (h : posLit b = true) (env : VarEnv) (aenv : ArrEnv) :
    1 ≤ b.eval env aenv := by
  cases b <;> simp only [posLit] at h <;>
    first
      | exact Bool.noConfusion h
      | (simp only [GExpr.eval]; exact Nat.le_of_ble_eq_true h)

/-- **The `≤` analysis is sound.** -/
theorem leSyn_sound (bs : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv)
    (hb : BoundsHold env aenv bs) :
    ∀ (fuel : Nat) (e f : GExpr), leSyn bs fuel e f = true →
      e.eval env aenv ≤ f.eval env aenv := by
  intro fuel
  induction fuel with
  | zero => intro e f h; simp [leSyn] at h
  | succ n ih =>
    intro e f h
    simp only [leSyn, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · have : e = f := eq_of_beq h
      subst this; exact Nat.le_refl _
    · cases f with
      | add a b =>
          simp only [Bool.or_eq_true] at h
          rcases h with h | h
          · have := ih e a h; simp only [GExpr.eval]; omega
          · have := ih e b h; simp only [GExpr.eval]; omega
      | var _ => simp at h
      | lit _ => simp at h
      | sub _ _ => simp at h
      | mul _ _ => simp at h
      | div _ _ => simp at h
      | pow _ _ => simp at h
      | mod _ _ => simp at h
      | idx _ _ => simp at h
    · cases e with
      | lit k =>
          cases f with
          | lit m => simp only [GExpr.eval]; exact Nat.le_of_ble_eq_true h
          | var _ => simp at h
          | add _ _ => simp at h
          | sub _ _ => simp at h
          | mul _ _ => simp at h
          | div _ _ => simp at h
          | pow _ _ => simp at h
          | mod _ _ => simp at h
          | idx _ _ => simp at h
      | sub a b => have := ih a f h; simp only [GExpr.eval]; omega
      | div a b =>
          have h1 := ih a f h
          have h2 := Nat.div_le_self (a.eval env aenv) (b.eval env aenv)
          simp only [GExpr.eval]; omega
      | mod a b =>
          have h1 := ih a f h
          have h2 := Nat.mod_le (a.eval env aenv) (b.eval env aenv)
          simp only [GExpr.eval]; omega
      | var v =>
          have h' : (match binderBound bs v with
                     | some b => leSyn bs n b f
                     | none   => false) = true := h
          cases hbv : binderBound bs v with
          | none => rw [hbv] at h'; simp at h'
          | some b =>
              rw [hbv] at h'
              have h1 := hb v b hbv
              have h2 := ih b f h'
              omega
      | add a b =>
          cases f with
          | add c d =>
              simp only [Bool.and_eq_true] at h
              have h1 := ih a c h.1
              have h2 := ih b d h.2
              simp only [GExpr.eval]; omega
          | var _ => simp at h
          | lit _ => simp at h
          | sub _ _ => simp at h
          | mul _ _ => simp at h
          | div _ _ => simp at h
          | pow _ _ => simp at h
          | mod _ _ => simp at h
          | idx _ _ => simp at h
      | mul _ _ => simp at h
      | pow _ _ => simp at h
      | idx _ _ => simp at h

/-- **The `<` analysis is sound** — hence a discharged local wire really is inside its width. -/
theorem ltSyn_sound (bs : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv)
    (hb : BoundsHold env aenv bs) :
    ∀ (fuel : Nat) (e f : GExpr), ltSyn bs fuel e f = true →
      e.eval env aenv < f.eval env aenv := by
  intro fuel
  induction fuel with
  | zero => intro e f h; simp [ltSyn] at h
  | succ n ih =>
    intro e f h
    simp only [ltSyn, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · cases f with
      | add a b =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · have h1 := leSyn_sound bs env aenv hb n e a h.1
            have h2 := posLit_sound h.2 env aenv
            simp only [GExpr.eval]; omega
          · have h1 := leSyn_sound bs env aenv hb n e b h.1
            have h2 := posLit_sound h.2 env aenv
            simp only [GExpr.eval]; omega
      | var _ => simp at h
      | lit _ => simp at h
      | sub _ _ => simp at h
      | mul _ _ => simp at h
      | div _ _ => simp at h
      | pow _ _ => simp at h
      | mod _ _ => simp at h
      | idx _ _ => simp at h
    · cases e with
      | lit k =>
          cases f with
          | lit m => simp only [GExpr.eval]; exact Nat.le_of_ble_eq_true h
          | var _ => simp at h
          | add _ _ => simp at h
          | sub _ _ => simp at h
          | mul _ _ => simp at h
          | div _ _ => simp at h
          | pow _ _ => simp at h
          | mod _ _ => simp at h
          | idx _ _ => simp at h
      | var _ => simp at h
      | add _ _ => simp at h
      | sub _ _ => simp at h
      | mul _ _ => simp at h
      | div _ _ => simp at h
      | pow _ _ => simp at h
      | mod _ _ => simp at h
      | idx _ _ => simp at h
    · cases e with
      | var v =>
          have h' : (match binderBound bs v with
                     | some b => leSyn bs n b f
                     | none   => false) = true := h
          cases hbv : binderBound bs v with
          | none => rw [hbv] at h'; simp at h'
          | some b =>
              rw [hbv] at h'
              have h1 := hb v b hbv
              have h2 := leSyn_sound bs env aenv hb n b f h'
              omega
      | sub a b => have := ih a f h; simp only [GExpr.eval]; omega
      | div a b =>
          have h1 := ih a f h
          have h2 := Nat.div_le_self (a.eval env aenv) (b.eval env aenv)
          simp only [GExpr.eval]; omega
      | mod a b =>
          have h1 := ih a f h
          have h2 := Nat.mod_le (a.eval env aenv) (b.eval env aenv)
          simp only [GExpr.eval]; omega
      | add a b =>
          cases f with
          | add c d =>
              simp only [Bool.or_eq_true, Bool.and_eq_true] at h
              rcases h with h | h
              · have h1 := leSyn_sound bs env aenv hb n a c h.1
                have h2 := ih b d h.2
                simp only [GExpr.eval]; omega
              · have h1 := ih a c h.1
                have h2 := leSyn_sound bs env aenv hb n b d h.2
                simp only [GExpr.eval]; omega
          | var _ => simp at h
          | lit _ => simp at h
          | sub _ _ => simp at h
          | mul _ _ => simp at h
          | div _ _ => simp at h
          | pow _ _ => simp at h
          | mod _ _ => simp at h
          | idx _ _ => simp at h
      | lit _ => simp at h
      | mul _ _ => simp at h
      | pow _ _ => simp at h
      | idx _ _ => simp at h

/-- Search depth for the syntactic analysis.  Bounded on purpose: an unbounded search that must
    terminate is a well-founded definition, and a well-founded definition does not reduce under
    `rfl`, which every pinned verdict in `WFDemo.lean` needs. -/
def wfFuel : Nat := 24

/-- **THE DISCHARGE, ITEM 1.** -/
theorem wireInWidth_of_ltSyn {bs : List (String × GExpr)} {wire w : GExpr} {aenv : ArrEnv}
    (h : ltSyn bs wfFuel wire w = true) : WireInWidth aenv bs wire w := by
  intro env hb
  exact ltSyn_sound bs env aenv hb wfFuel wire w h

/-! ## §3. ITEM 1, THE OTHER HALF — REFUTING an out-of-width wire

An undischarged wire is not a defect; an out-of-width wire is.  Separating them is the whole point,
so refutation is a WITNESS: an environment in which every binder respects its bound and the wire is
nonetheless outside the width.  The witness is CHECKED (`boundsCheck`), so the search that proposes
it needs no proof of its own. -/

/-- Every binder in `bs` is below its (innermost) bound in `env`. -/
def boundsCheck (env : VarEnv) (aenv : ArrEnv) (bs : List (String × GExpr)) : Bool :=
  bs.all (fun p => match binderBound bs p.1 with
                   | some b => ltB ((GExpr.var p.1).eval env aenv) (b.eval env aenv)
                   | none   => false)

theorem boundsCheck_sound {env : VarEnv} {aenv : ArrEnv} {bs : List (String × GExpr)}
    (h : boundsCheck env aenv bs = true) : BoundsHold env aenv bs := by
  intro v b hv
  unfold binderBound at hv
  cases hf : bs.reverse.find? (fun p => p.1 == v) with
  | none => rw [hf] at hv; simp at hv
  | some p =>
      rw [hf] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      have hp1 : p.1 = v := by
        have := List.find?_some hf
        exact eq_of_beq this
      have hmem : p ∈ bs := by
        have := List.mem_of_find?_eq_some hf
        exact List.mem_reverse.mp this
      have hall := (List.all_eq_true.mp h) p hmem
      rw [hp1] at hall
      unfold binderBound at hall
      rw [hf] at hall
      simp only [Option.map_some, hv] at hall
      exact ltB_lt hall

/-- The wire is OUTSIDE the width at a witness environment that respects every binder bound. -/
def refutesWire (env : VarEnv) (aenv : ArrEnv) (bs : List (String × GExpr)) (wire w : GExpr) :
    Bool :=
  boundsCheck env aenv bs && !(ltB (wire.eval env aenv) (w.eval env aenv))

/-- **THE REFUTATION, ITEM 1** — against §2's `WireInWidth`. -/
theorem refutesWire_sound {env : VarEnv} {aenv : ArrEnv} {bs : List (String × GExpr)}
    {wire w : GExpr} (h : refutesWire env aenv bs wire w = true) :
    ¬ WireInWidth aenv bs wire w := by
  intro hW
  simp only [refutesWire, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hb := boundsCheck_sound h.1
  have hlt := hW env hb
  have : ltB (wire.eval env aenv) (w.eval env aenv) = true := by
    unfold ltB; exact Nat.ble_eq_true_of_le hlt
  rw [this] at h
  exact Bool.noConfusion h.2

/-! ### …and the SAME refutation against lane CORE's own `inRangeProp`

`Obligation.localWire`'s meaning is the nested-quantifier form.  Refuting THAT needs the witness
supplied one binder at a time, checking each bound in the environment built so far — which is
exactly `inRangeProp`'s shape, so the proof is a four-line induction. -/

/-- Build the witness environment binder by binder, checking each bound as it goes. -/
def witnessEnv (aenv : ArrEnv) : VarEnv → List (String × GExpr) → List Nat → Option VarEnv
  | env, [], _ => some env
  | env, (v, n) :: bs, xs =>
      match xs with
      | []        => none
      | x :: xs'  => if Nat.ble (x + 1) (n.eval env aenv) then
                       witnessEnv aenv ((v, x) :: env) bs xs'
                     else none

/-- **THE REFUTATION, ITEM 1, in lane CORE's form.** -/
theorem witnessEnv_refutes (aenv : ArrEnv) :
    ∀ (bs : List (String × GExpr)) (xs : List Nat) (env env' : VarEnv) (wire w : GExpr),
      witnessEnv aenv env bs xs = some env' →
      ¬ (wire.eval env' aenv < w.eval env' aenv) →
      ¬ inRangeProp aenv env bs wire w := by
  intro bs
  induction bs with
  | nil =>
      intro xs env env' wire w h hlt hP
      simp only [witnessEnv, Option.some.injEq] at h
      subst h
      exact hlt hP
  | cons p bs ih =>
      intro xs env env' wire w h hlt hP
      obtain ⟨v, n⟩ := p
      cases xs with
      | nil => simp [witnessEnv] at h
      | cons x xs' =>
          simp only [witnessEnv] at h
          by_cases hc : Nat.ble (x + 1) (n.eval env aenv) = true
          · rw [if_pos hc] at h
            have hx : x < n.eval env aenv := Nat.le_of_ble_eq_true hc
            simp only [inRangeProp] at hP
            exact ih xs' ((v, x) :: env) env' wire w h hlt (hP x hx)
          · rw [if_neg hc] at h; simp at h

/-! ## §4. ITEM 2 ★ — WIRE DISJOINTNESS: injectivity of the map, REFUTED BY WITNESS

This is the headline.  `ctrl q (X q)` type-checks today, elaborates, lowers, and is accepted by
every shipped guard (`Exercise/Core/WFDemo.lean` §2b runs the census).  Under widths + maps it can
arise in exactly one way through PLACEMENT — a map that is not injective on `[0, w)` — and here
that is a refusal with the colliding pair attached. -/

/-- An index expression whose only free variable is the map's bound local index `#i`. -/
def closedAtIdx : GExpr → Bool
  | .var s => s == idxVar
  | .lit _ => true
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => closedAtIdx a && closedAtIdx b
  | .idx _ _ => false

theorem closedAtIdx_eval : ∀ (e : GExpr), closedAtIdx e = true →
    ∀ (i : Nat) (env : VarEnv) (aenv : ArrEnv),
      e.eval ((idxVar, i) :: env) aenv = e.eval [(idxVar, i)] [] := by
  intro e
  induction e with
  | var s =>
      intro h i env aenv
      have hs : idxVar = s := (eq_of_beq (by simpa only [closedAtIdx] using h)).symm
      subst hs
      simp [GExpr.eval]
  | lit n => intro _ i env aenv; rfl
  | add a b iha ihb =>
      intro h i env aenv
      simp only [closedAtIdx, Bool.and_eq_true] at h
      simp only [GExpr.eval, iha h.1 i env aenv, ihb h.2 i env aenv]
  | sub a b iha ihb =>
      intro h i env aenv
      simp only [closedAtIdx, Bool.and_eq_true] at h
      simp only [GExpr.eval, iha h.1 i env aenv, ihb h.2 i env aenv]
  | mul a b iha ihb =>
      intro h i env aenv
      simp only [closedAtIdx, Bool.and_eq_true] at h
      simp only [GExpr.eval, iha h.1 i env aenv, ihb h.2 i env aenv]
  | div a b iha ihb =>
      intro h i env aenv
      simp only [closedAtIdx, Bool.and_eq_true] at h
      simp only [GExpr.eval, iha h.1 i env aenv, ihb h.2 i env aenv]
  | pow a b iha ihb =>
      intro h i env aenv
      simp only [closedAtIdx, Bool.and_eq_true] at h
      simp only [GExpr.eval, iha h.1 i env aenv, ihb h.2 i env aenv]
  | mod a b iha ihb =>
      intro h i env aenv
      simp only [closedAtIdx, Bool.and_eq_true] at h
      simp only [GExpr.eval, iha h.1 i env aenv, ihb h.2 i env aenv]
  | idx n i ih => intro h; simp [closedAtIdx] at h

/-- **The global wire a local wire lands on**, when that is a number at all. -/
def closedImage (m : MapExpr) (i : Nat) : Option Nat :=
  match m with
  | .gen e    => if closedAtIdx e then some (e.eval [(idxVar, i)] []) else none
  | .table es => match es[i]? with
                 | some e => if closedE e then some (e.eval [] []) else none
                 | none   => none

theorem closedImage_eval (env : VarEnv) (aenv : ArrEnv) :
    ∀ (m : MapExpr) (i v : Nat), closedImage m i = some v → m.evalAt env aenv i = v := by
  intro m i v h
  cases m with
  | gen e =>
      simp only [closedImage] at h
      by_cases hc : closedAtIdx e = true
      · rw [if_pos hc] at h
        injection h with h
        simp only [MapExpr.evalAt, closedAtIdx_eval e hc i env aenv, h]
      · rw [if_neg hc] at h; exact absurd h (by simp)
  | table es =>
      simp only [closedImage, MapExpr.evalAt] at h ⊢
      cases he : es[i]? with
      | none => simp only [he] at h; exact absurd h (by simp)
      | some e =>
          simp only [he] at h ⊢
          by_cases hc : closedE e = true
          · simp only [if_pos hc, Option.some.injEq] at h
            rw [closedE_eval e hc env aenv, h]
          · simp only [if_neg hc] at h; exact absurd h (by simp)

/-- **A CHECKED collision certificate**: `i < j < w` and both land on the same global wire. -/
def isCollision (w : Nat) (m : MapExpr) (i j : Nat) : Bool :=
  ltB i j && ltB j w &&
  (match closedImage m i, closedImage m j with
   | some a, some b => a == b
   | _, _           => false)

/-- ★ **THE REFUTATION, ITEM 2.**  A checked collision makes the injectivity obligation FALSE —
    not merely undischarged.  This is what turns "`ctrl q (X q)` is accepted today" into
    "`ctrl q (X q)` is REFUSED here, and here is why". -/
theorem isCollision_refutes (g : String) {W : GExpr} {n : Nat} (hW : litWidth W = some n)
    (m : MapExpr) {i j : Nat} (h : isCollision n m i j = true) (env : VarEnv) (aenv : ArrEnv) :
    ¬ (Obligation.injective g W m).holds env aenv := by
  simp only [isCollision, Bool.and_eq_true] at h
  obtain ⟨⟨hij, hjn⟩, himg⟩ := h
  have hlt : i < j := ltB_lt hij
  have hjn' : j < n := ltB_lt hjn
  cases ha : closedImage m i with
  | none => rw [ha] at himg; exact absurd himg (by cases closedImage m j <;> simp)
  | some a =>
    cases hb : closedImage m j with
    | none => rw [ha, hb] at himg; exact absurd himg (by simp)
    | some b =>
      rw [ha, hb] at himg
      have hab : a = b := eq_of_beq himg
      intro hH
      have hWe : W.eval env aenv = n := litWidth_eval hW env aenv
      have hi' : i < W.eval env aenv := by rw [hWe]; omega
      have hj' : j < W.eval env aenv := by rw [hWe]; exact hjn'
      have he : m.evalAt env aenv i = m.evalAt env aenv j := by
        rw [closedImage_eval env aenv m i a ha, closedImage_eval env aenv m j b hb, hab]
      have := hH i j hi' hj' he
      omega

/-- UNVERIFIED SEARCH for a collision — its output is re-checked by `isCollision`. -/
def findCollision (w : Nat) (m : MapExpr) : Option (Nat × Nat) :=
  (((List.range w).map (fun i =>
      (List.range w).filterMap (fun j => if isCollision w m i j then some (i, j) else none))).flatten).head?

/-- A CHECKED escape certificate: local wire `i < w` lands at `v ≥ outer`. -/
def isEscape (w o : Nat) (m : MapExpr) (i v : Nat) : Bool :=
  ltB i w && (closedImage m i == some v) && !(ltB v o)

/-- **THE REFUTATION, ITEM 2b** — the image bound. -/
theorem isEscape_refutes (g : String) {W outer : GExpr} {n o : Nat}
    (hW : litWidth W = some n) (hO : litWidth outer = some o)
    (m : MapExpr) {i v : Nat} (h : isEscape n o m i v = true) (env : VarEnv) (aenv : ArrEnv) :
    ¬ (Obligation.fits g W m outer).holds env aenv := by
  simp only [isEscape, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hiw, himg⟩, hno⟩ := h
  have hiw' : i < n := ltB_lt hiw
  have himg' : closedImage m i = some v := eq_of_beq himg
  intro hH
  have hWe : W.eval env aenv = n := litWidth_eval hW env aenv
  have hOe : outer.eval env aenv = o := litWidth_eval hO env aenv
  have hi' : i < W.eval env aenv := by rw [hWe]; exact hiw'
  have := hH i hi'
  rw [closedImage_eval env aenv m i v himg', hOe] at this
  have : ltB v o = true := by unfold ltB; exact Nat.ble_eq_true_of_le this
  rw [this] at hno
  exact Bool.noConfusion hno

/-- UNVERIFIED SEARCH for an escaping wire. -/
def findEscape (w o : Nat) (m : MapExpr) : Option (Nat × Nat) :=
  ((List.range w).filterMap (fun i =>
      match closedImage m i with
      | some v => if isEscape w o m i v then some (i, v) else none
      | none   => none)).head?

/-! ## §5. THE ADJUDICATOR — obligations in, verdict out

Lane CORE returns `Obligation`s.  This is the function that decides which of them are DEFECTS. -/

/-- Every variable of `e` is one of `names`, and `e` reads no array parameter — so a witness
    assignment to `names` DETERMINES `e.eval`, rather than letting an unbound name read as 0. -/
def groundedUnder (names : List String) (e : GExpr) : Bool :=
  (e.freeVars names).isEmpty && e.arrSyms.isEmpty

/-- Refute one residual obligation, or leave it residual. -/
def adjudicate (o : Obligation) : Option Refusal :=
  match o with
  | .injective g w m =>
      match litWidth w with
      | none   => none
      | some n =>
          match findCollision n m with
          | none        => none
          | some (i, j) =>
              match closedImage m i with
              | some v => some (.mapNotInjective g w m i j v)
              | none   => none
  | .fits g w m outer =>
      match litWidth w, litWidth outer with
      | some n, some ov =>
          match findEscape n ov m with
          | none        => none
          | some (i, v) => some (.mapEscapes g w m outer i v ov)
      | _, _ => none
  | .localWire g bs wire w =>
      -- ⚠ REFUTE ONLY WHAT THE WITNESS ACTUALLY DETERMINES.  `GExpr.eval` sends an unbound
      -- variable to 0 (GateLang.lean:57) — the very hazard `GExpr.freeVars` exists to catch
      -- ("a typo must not silently read as qubit 0", GateLang.lean:104).  Without this guard the
      -- checker REFUTES `andChain`'s wire `0 < n + (n-2)` by reading `n` as 0, which is not a
      -- defect in the gadget but a defect in the refuter.  Both `wire` and `width` must be
      -- ground under the binder names before any witness is believed.
      let names := bs.map Prod.fst
      -- ⚠ INNERMOST FIRST: `GExpr.eval` takes the FIRST binding, and `bs` is outermost-first,
      -- so the witness environment is the REVERSE.  Without it a shadowed binder is read at the
      -- outer bound — which is exactly the defect §2 records in lane CORE's `Ctx.localOK`.
      let maxWit : List (String × Nat) :=
        (bs.map (fun p => (p.1, match litWidth p.2 with | some k => k - 1 | none => 0))).reverse
      let zeroWit : List (String × Nat) := (bs.map (fun p => (p.1, 0))).reverse
      if !(groundedUnder names wire && groundedUnder names w) then none
      else if refutesWire maxWit [] bs wire w then
        some (.wireOutOfWidth g wire w maxWit (wire.eval maxWit []) (w.eval maxWit []))
      else if refutesWire zeroWit [] bs wire w then
        some (.wireOutOfWidth g wire w zeroWit (wire.eval zeroWit []) (w.eval zeroWit []))
      else none

/-! ## §6. ITEM 1, THE GADGET-DEFINITION CHECKER

Lane CORE raises `localWire` obligations DURING INLINING, i.e. per CALL SITE.  A gadget with no
caller is never checked, and a gadget with ten callers is checked ten times.  The condition is a
property of the DEFINITION, so here it is checked there — once, before any program exists. -/

/-- A local wire OCCURRENCE inside a gadget body: the binders in scope (outermost first), the
    compile-time predicates guarding it, and the wire expression.

    ⚠ `guards` exists because of a defect this lane found in the obligation LANGUAGE, not in the
    code: lane CORE's `inlineS` descends into BOTH arms of a compile-time `ite` and emits their
    obligations unconditionally.  `Exercise/Oracles.lean`'s `mcz` guards its `andChain` call with
    `ite (nonzero (n-2))` precisely because the chain's wires are out of range at `n = 2` — so the
    unconditional obligation is FALSE at `n = 2` for a program that is correct.  An obligation with
    no hypothesis field cannot state the condition that actually holds. -/
structure WireSite where
  binders : List (String × GExpr)
  guards  : List SPred
  wire    : GExpr
deriving Repr, DecidableEq

/-- Every local wire a body touches. -/
def wireSites : List (String × GExpr) → List SPred → SCirc → List WireSite
  | _,  _,  .skip          => []
  | bs, gs, .seq a b       => wireSites bs gs a ++ wireSites bs gs b
  | bs, gs, .gate _ q      => [⟨bs, gs, q⟩]
  | bs, gs, .ctrl c b      => ⟨bs, gs, c⟩ :: wireSites bs gs b
  | bs, gs, .measure q _   => [⟨bs, gs, q⟩]
  | bs, gs, .when_ _ b     => wireSites bs gs b
  | bs, gs, .ite p a b     => wireSites bs (gs ++ [p]) a ++ wireSites bs (gs ++ [.not p]) b
  -- LANE FIX (2026-08-14): `for_` now carries BOTH bounds.  ⚠ Only the UPPER bound is recorded,
  -- because `WireSite.binders` (and `inRangeProp`) mean `∀ x < n`.  On a loop that really runs
  -- `lo ≤ x < hi` that is a STRONGER demand than the program makes, so a site left residual here
  -- is conservative and a site discharged here is still sound.
  | bs, gs, .for_ v _lo hi b => wireSites (bs ++ [(v, hi)]) gs b
  | _,  _,  .callG _ _ _   => []   -- the callee's own wires; checked at the callee's definition

/-- The verdict on one wire occurrence. -/
inductive WireVerdict where
  | discharged (why : String)
  | refuted (r : Refusal)
  | residual (site : WireSite)
deriving Repr

/-- **Adjudicate one local wire against the declared width.**

    ⚠ A wire under a compile-time guard is never REFUTED, only left residual: the guard may be
    exactly what makes it true (see `WireSite.guards`). -/
def checkWire (g : String) (w : GExpr) (s : WireSite) : WireVerdict :=
  if ltSyn s.binders wfFuel s.wire w then
    .discharged "syntactic: wire < width under the binders in scope"
  else
    match (if s.guards.isEmpty then adjudicate (.localWire g s.binders s.wire w) else none) with
    | some r => .refuted r
    | none   => .residual s

/-- **The gadget-definition checker for ITEM 1.** -/
def checkGadget (d : SGadgetDef) : List WireVerdict :=
  (wireSites [] [] d.body).map (checkWire d.name d.width)

/-- Only the refusals. -/
def gadgetRefusals (d : SGadgetDef) : List Refusal :=
  (checkGadget d).filterMap (fun v => match v with | .refuted r => some r | _ => none)

/-- The whole library. -/
def envWireRefusals (genv : SGadgetEnv) : List Refusal := genv.flatMap gadgetRefusals

/-- **The top-level program is a gadget too** — no parameters, and the program width as its width.
    Lane CORE checks the top level with `Ctx.localOK`'s two shapes; routing it through the same
    checker as the library is the point of having ONE checker. -/
def programAsGadget (w : GExpr) (prog : SCirc) : SGadgetDef :=
  { name := "«program»", params := [], width := w, body := prog }

/-! ## §7. ITEM 3 — CALL ARITY, checked at every call site in the library

Lane CORE's `inlineS` already REFUSES an arity mismatch, and that is the substantive difference
from the frozen tree: there, `Circ.callsWellFormed` exists and computes the same predicate, but
`Circ.expand1` / `Circ.instantiate` NEVER CONSULT IT (`FormalRV/Lang/SPECS.md:122`,
`FormalRV/Lang/NORM.md:89` both record this), so the check is ADVISORY and was in fact skipped —
see `Exercise/Core/WFDemo.lean` §3b for the reproduction.

What this section adds is the ENVIRONMENT-LEVEL sweep (a gadget that miscalls another is refused
before any program is written) and the WIRE-arity check a table map needs. -/

/-- Arity refusals raised by the calls inside one body. -/
def callArityRefusals (genv : SGadgetEnv) (menv : SMapEnv) (caller : String) : SCirc → List Refusal
  | .skip => []
  | .seq a b | .ite _ a b => callArityRefusals genv menv caller a ++ callArityRefusals genv menv caller b
  | .gate _ _ | .measure _ _ => []
  | .ctrl _ b | .when_ _ b | .for_ _ _ _ b => callArityRefusals genv menv caller b
  | .callG g args m =>
      let gname := match SCirc.stripRev g with | some g0 => g0 | none => g
      let mapRefs : List Refusal :=
        match m with
        | .inline _ => []
        | .named nm as =>
            match menv.find nm with
            | none   => [.mapArity caller nm 0 as.length]
            | some d => if d.params.length == as.length then []
                        else [.mapArity caller nm d.params.length as.length]
      match genv.find gname with
      | none   => .unknownCallee caller gname :: mapRefs
      | some d =>
          (if d.params.length == args.length then []
           else [.gadgetArity caller gname d.params.length args.length]) ++
          -- WIRE arity: a table map must cover the callee's whole width.
          (let w := d.width.subst (d.params.zip args)
           match litWidth w, m with
           | some n, .inline (.table es) =>
               if Nat.ble n es.length then [] else [.mapTooNarrow caller gname n es.length]
           | some n, .named nm as =>
               match menv.find nm with
               | some md =>
                   (match md.body.subst (md.params.zip as) with
                    | .table es => if Nat.ble n es.length then []
                                   else [.mapTooNarrow caller gname n es.length]
                    | .gen _ => [])
               | none => []
           | _, _ => []) ++
          mapRefs

/-- **Every call in the library has the right arity** — the sweep. -/
def envArityRefusals (genv : SGadgetEnv) (menv : SMapEnv) : List Refusal :=
  genv.flatMap (fun d => callArityRefusals genv menv d.name d.body)

/-! ## §8. ITEM 2c — the aliasing a MAP cannot cause, and cannot prevent

A gadget body may name the same wire twice all by itself (`ctrl 0 (X 0)` at width 1).  No map can
prevent that, so lane CORE's `aliasViolations` runs on the INLINED term; this wraps it as a
refusal so it participates in one verdict. -/

/-- The CONTROL WIRE of every `ctrl` whose body touches that same wire.  Lane CORE's
    `aliasViolations` returns a rendered sentence; a refusal needs the wire itself, so this
    re-traverses rather than parsing a message back apart. -/
def selfControlWires : SCirc → List String
  | .skip | .gate _ _ | .measure _ _ | .callG _ _ _ => []
  | .seq a b | .ite _ a b => selfControlWires a ++ selfControlWires b
  | .when_ _ b | .for_ _ _ _ b => selfControlWires b
  | .ctrl c b =>
      (if (aliasViolations.touchedWires b).contains c then [c.pretty] else []) ++ selfControlWires b

def aliasRefusals (c : SCirc) : List Refusal :=
  (selfControlWires c).map (fun s => .selfControl s)

/-! ## §9. THE VERDICT

⚠ ONE ANALYSIS, APPLIED EVERYWHERE.  Lane CORE raises a `localWire` obligation at every CALL SITE,
using `Ctx.localOK`'s two shapes.  On `qftInv[n]` that leaves the whole rotation ladder residual
(`t`'s bound is `i`, not the width).  §2's analysis settles those, so `wfDischarge` runs it over
CORE's residuals as well — otherwise the ledger would report as "open" exactly the obligations this
lane exists to close. -/

/-- Discharge an obligation lane CORE left residual, using §2's analysis. -/
def wfDischarge (o : Obligation) : Option String :=
  match o with
  | .localWire _ bs wire w =>
      if ltSyn bs wfFuel wire w then
        some "WF: wire < width, syntactically, under the binders in scope"
      else none
  | _ => none

/-- What a checked program carries. -/
structure WFReport where
  circ         : Circ
  /-- Refused — each with a checked witness. -/
  refusals     : List Refusal
  /-- Discharged syntactically, with the reason (lane CORE's discharges, then this lane's). -/
  discharged   : List (Obligation × String)
  /-- Neither: honest residual proof obligations. -/
  residual     : List Obligation
  /-- Local-wire occurrences the gadget checker could not settle. -/
  wireResidual : List WireSite
deriving Repr

/-- **THE CHECKER.**  Library sweep, then elaboration, then adjudication of what CORE reported. -/
def wfCheck (genv : SGadgetEnv) (menv : SMapEnv) (w : GExpr) (prog : SCirc)
    (fuel : Nat := 64) : Except (List Refusal) WFReport :=
  -- The library sweep, THEN the program's own calls: a top-level arity mistake gets a `Refusal`
  -- with a message, not only the `ElabErr` that stops elaboration.
  let libRefusals := envArityRefusals genv menv ++ envWireRefusals genv
                     ++ callArityRefusals genv menv "«program»" prog
                     ++ gadgetRefusals (programAsGadget w prog)
  match elabProgram genv menv w prog fuel with
  | .error e => .error (libRefusals ++ [.elabFailed e])
  | .ok r =>
      let adjudicated := r.residual.filterMap adjudicate
      let open' := r.residual.filter (fun o => (adjudicate o).isNone)
      let wfDone := open'.filterMap (fun o => (wfDischarge o).map (fun s => (o, s)))
      let stillResidual := open'.filter (fun o => (wfDischarge o).isNone)
      let inlined := (inlineS (Ctx.top genv menv w) fuel prog).toOption
      let alias := match inlined with | some io => aliasRefusals io.circ | none => []
      let all := libRefusals ++ adjudicated ++ alias
      if all.isEmpty then
        .ok ⟨r.circ, [], r.discharged ++ wfDone, stillResidual,
             (genv ++ [programAsGadget w prog]).flatMap (fun d => (checkGadget d).filterMap
               (fun v => match v with | .residual s => some s | _ => none))⟩
      else .error all

/-- The verdict as text. -/
def wfVerdict (genv : SGadgetEnv) (menv : SMapEnv) (w : GExpr) (prog : SCirc)
    (fuel : Nat := 64) : String :=
  match wfCheck genv menv w prog fuel with
  | .error rs => refusalReport rs
  | .ok r =>
      "ACCEPTED.  discharged " ++ toString r.discharged.length ++
      ", residual " ++ toString r.residual.length ++
      ", wire-residual " ++ toString r.wireResidual.length

/-- Counts only: `(refusals, discharged, residual)`. -/
def wfCounts (genv : SGadgetEnv) (menv : SMapEnv) (w : GExpr) (prog : SCirc)
    (fuel : Nat := 64) : Nat × Nat × Nat :=
  match wfCheck genv menv w prog fuel with
  | .error rs => (rs.length, 0, 0)
  | .ok r     => (0, r.discharged.length, r.residual.length)

/-- The item-1 ledger for a whole library: `(discharged, refuted, residual)`. -/
def wireLedger (genv : SGadgetEnv) : Nat × Nat × Nat :=
  let vs := genv.flatMap checkGadget
  ( (vs.filter (fun v => match v with | .discharged _ => true | _ => false)).length
  , (vs.filter (fun v => match v with | .refuted _ => true | _ => false)).length
  , (vs.filter (fun v => match v with | .residual _ => true | _ => false)).length )

end Exercise.Core.WF
