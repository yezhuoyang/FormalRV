/-
  FormalRV.QParamSpec.DefEnvCongr — **TWO `.prog` FILES, ONE PROOF.**

  `QParamCtxCongr` answers "same block, same table, different CONTEXTS".  This file answers the
  other half of what sharing a gadget between papers needs: **same expression, same context,
  different `DefEnv`s**.

  ★ THE POINT.  When two artifacts declare the same gadget — `40_Lookup.prog` and
  `60_GE2021.prog`'s `unaryQROMSegCoh`, `70_Gidney2025.prog` and `60_GE2021.prog`'s shared
  arithmetic — their `qparmspec_defs` tables are DIFFERENT CONSTANTS.  A row proved against one
  cannot be quoted against the other, however identical the circuits, because `SExpr.evalF` takes
  the table as an argument.  What actually matters is far weaker: the two tables need only agree
  on the `define`s the expression can REACH.

  ⚠ REACHABILITY MUST BE A CLOSED SET, NOT A FIXPOINT.  `DefClosedOn de S` says every body found
  through `S` calls only names in `S`.  The caller supplies `S` — for the QROM writers it is
  `{xorLow, bit}` — and closure is then a finite check.  A genuine least-fixpoint would be the
  honest statement and is far harder to use.

  ⚠ THE `.app` ARM IS THE ONLY ONE THAT CONSUMES FUEL, so it is the only arm that needs the OUTER
  induction; every other arm is structural at the SAME fuel.  That is why the proof is an
  induction on fuel whose body is an induction on the expression, and not the other way round.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.QParamCtxCongr

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec

namespace DefCongr

/-! ## §1 THE `define` NAMES AN EXPRESSION CAN CALL

⚠ DIRECT calls only — the transitive closure is the caller's `DefClosedOn` obligation.  Blind to
binders, exactly as `SExpr.varsOf` is. -/

def SExpr.appsOf : SExpr → List String
  | .var _ => []
  | .lit _ => []
  | .neg a | .sqrt a | .log2 a | .exp a | .sin a | .cos a | .isqrt a | .ilog2 a | .floorE a =>
      SExpr.appsOf a
  | .add a b | .sub a b | .mul a b | .div a b | .fdiv a b | .mod a b | .pow a b | .shr a b
  | .max a b | .min a b | .xor a b | .omega a b => SExpr.appsOf a ++ SExpr.appsOf b
  | .sum _ bd bo | .prod _ bd bo => SExpr.appsOf bd ++ SExpr.appsOf bo
  | .pi | .iota => []
  | .idx _ i | .amp _ i => SExpr.appsOf i
  | .app nm as => nm :: (as.map SExpr.appsOf).flatten
  | .appFun nm as x => nm :: ((as.map SExpr.appsOf).flatten ++ SExpr.appsOf x)
  | .bandRead _ lo hi st => SExpr.appsOf lo ++ SExpr.appsOf hi ++ SExpr.appsOf st
  | .iteCmp _ l r a b =>
      SExpr.appsOf l ++ SExpr.appsOf r ++ SExpr.appsOf a ++ SExpr.appsOf b

/-- every name of `S` resolves the same way in both tables. -/
def DefAgreeOn (de1 de2 : DefEnv) (S : List String) : Prop :=
  ∀ nm ∈ S, de1.find? (fun p => p.1 == nm) = de2.find? (fun p => p.1 == nm)

/-- …and `S` is CLOSED: nothing reachable through it calls outside it. -/
def DefClosedOn (de : DefEnv) (S : List String) : Prop :=
  ∀ nm ∈ S, ∀ d : String × Defn, de.find? (fun p => p.1 == nm) = some d →
    ∀ x ∈ SExpr.appsOf d.2.body, x ∈ S

/-- `e` calls only names of `S`. -/
def CallsWithin (S : List String) (e : SExpr) : Prop := ∀ x ∈ SExpr.appsOf e, x ∈ S

theorem CallsWithin.appL {S : List String} {a b : SExpr}
    (h : CallsWithin S (SExpr.add a b)) : CallsWithin S a := by
  intro x hx; exact h x (by simp [SExpr.appsOf, hx])

/-! ## §2 THE CONGRUENCE -/

/-- ★ the `.app` arm, written out.  ⚠ `rw` cannot fire on `evalF`'s `match` without this. -/
theorem evalF_app_unfold (de : DefEnv) (f : Nat) (c : Ctx) (nm : String) (as : List SExpr) :
    SExpr.evalF de (f + 1) c (.app nm as)
      = match de.find? (fun p => p.1 == nm) with
        | none => 0
        | some (_, d) =>
            SExpr.evalF de f
              { c with vars := (d.params.zip (as.map (fun a => SExpr.evalF de f c a)))
                                 ++ c.vars } d.body := by
  simp only [SExpr.evalF]
  rfl

/-- ★ …and the `.appFun` arm.  ⚠ THE AMPLITUDE ARGUMENT IS BOUND THROUGH `d.second`, not through
`d.params` — binding it as a plain value would lose the family. -/
theorem evalF_appFun_unfold (de : DefEnv) (f : Nat) (c : Ctx) (nm : String) (as : List SExpr)
    (x : SExpr) :
    SExpr.evalF de (f + 1) c (.appFun nm as x)
      = match de.find? (fun p => p.1 == nm) with
        | none => 0
        | some (_, d) =>
            SExpr.evalF de f
              { c with vars := (d.second.zip [SExpr.evalF de f c x])
                                 ++ (d.params.zip (as.map (fun a => SExpr.evalF de f c a)))
                                 ++ c.vars } d.body := by
  simp only [SExpr.evalF]
  rfl

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`evalF` DOES NOT SEE A `DefEnv` BEYOND THE NAMES IT CAN REACH.** -/
theorem evalF_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) :
    ∀ (fuel : Nat) (e : SExpr), CallsWithin S e → ∀ c : Ctx,
      SExpr.evalF de1 fuel c e = SExpr.evalF de2 fuel c e := by
  intro fuel
  induction fuel with
  | zero =>
      intro e
      induction e using SExpr.recAll with
      | var s => intro _ _; simp only [SExpr.evalF]
      | lit n => intro _ _; simp only [SExpr.evalF]
      | pi => intro _ _; simp only [SExpr.evalF]
      | iota => intro _ _; simp only [SExpr.evalF]
      | neg a ih | sqrt a ih | log2 a ih | exp a ih | sin a ih | cos a ih
      | isqrt a ih | ilog2 a ih | floorE a ih =>
          intro hc c
          simp only [SExpr.evalF, ih (fun x hx => hc x (by simp [SExpr.appsOf, hx])) c]
      | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
      | fdiv a b iha ihb | mod a b iha ihb | pow a b iha ihb | shr a b iha ihb
      | max a b iha ihb | min a b iha ihb | xor a b iha ihb | omega a b iha ihb =>
          intro hc c
          simp only [SExpr.evalF,
            iha (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inl hx)) c,
            ihb (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inr hx)) c]
      | idx nm i ih | amp nm i ih =>
          intro hc c
          simp only [SExpr.evalF, ih (fun x hx => hc x (by simp [SExpr.appsOf, hx])) c]
      | bandRead sp lo hi st ihlo ihhi ihst =>
          intro hc c
          simp only [SExpr.evalF,
            ihlo (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c,
            ihhi (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c,
            ihst (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c]
      | iteCmp op l r a b ihl ihr iha ihb =>
          intro hc c
          simp only [SExpr.evalF,
            ihl (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c,
            ihr (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c,
            iha (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c,
            ihb (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c]
      | sum v bd bo ihbd ihbo =>
          intro hc c
          simp only [SExpr.evalF,
            ihbd (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inl hx)) c,
            fun z => ihbo (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inr hx))
              (c.withVar v z)]
      | prod v bd bo ihbd ihbo =>
          intro hc c
          simp only [SExpr.evalF,
            ihbd (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inl hx)) c,
            fun z => ihbo (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inr hx))
              (c.withVar v z)]
      | app f as _ => intro _ _; simp only [SExpr.evalF]
      | appFun f as x _ _ => intro _ _; simp only [SExpr.evalF]
  | succ f ihf =>
      intro e
      induction e using SExpr.recAll with
      | var s => intro _ _; simp only [SExpr.evalF]
      | lit n => intro _ _; simp only [SExpr.evalF]
      | pi => intro _ _; simp only [SExpr.evalF]
      | iota => intro _ _; simp only [SExpr.evalF]
      | neg a ih | sqrt a ih | log2 a ih | exp a ih | sin a ih | cos a ih
      | isqrt a ih | ilog2 a ih | floorE a ih =>
          intro hc c
          simp only [SExpr.evalF, ih (fun x hx => hc x (by simp [SExpr.appsOf, hx])) c]
      | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
      | fdiv a b iha ihb | mod a b iha ihb | pow a b iha ihb | shr a b iha ihb
      | max a b iha ihb | min a b iha ihb | xor a b iha ihb | omega a b iha ihb =>
          intro hc c
          simp only [SExpr.evalF,
            iha (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inl hx)) c,
            ihb (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inr hx)) c]
      | idx nm i ih | amp nm i ih =>
          intro hc c
          simp only [SExpr.evalF, ih (fun x hx => hc x (by simp [SExpr.appsOf, hx])) c]
      | bandRead sp lo hi st ihlo ihhi ihst =>
          intro hc c
          simp only [SExpr.evalF,
            ihlo (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c,
            ihhi (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c,
            ihst (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c]
      | iteCmp op l r a b ihl ihr iha ihb =>
          intro hc c
          simp only [SExpr.evalF,
            ihl (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c,
            ihr (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c,
            iha (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c,
            ihb (fun x hx => hc x (by simp [SExpr.appsOf]; tauto)) c]
      | sum v bd bo ihbd ihbo =>
          intro hc c
          simp only [SExpr.evalF,
            ihbd (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inl hx)) c,
            fun z => ihbo (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inr hx))
              (c.withVar v z)]
      | prod v bd bo ihbd ihbo =>
          intro hc c
          simp only [SExpr.evalF,
            ihbd (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inl hx)) c,
            fun z => ihbo (fun x hx => hc x (by simp [SExpr.appsOf]; exact Or.inr hx))
              (c.withVar v z)]
      | app nm as _ =>
          intro hc c
          have hnm : nm ∈ S := hc nm (by simp [SExpr.appsOf])
          have hargs : ∀ a ∈ as, CallsWithin S a := by
            intro a ha x hx
            refine hc x ?_
            simp only [SExpr.appsOf, List.mem_cons, List.mem_flatten, List.mem_map]
            exact Or.inr ⟨SExpr.appsOf a, ⟨a, ha, rfl⟩, hx⟩
          have hvals : as.map (fun a => SExpr.evalF de1 f c a)
              = as.map (fun a => SExpr.evalF de2 f c a) :=
            List.map_congr_left (fun a ha => ihf a (hargs a ha) c)
          rw [evalF_app_unfold de1 f c nm as, evalF_app_unfold de2 f c nm as, hag nm hnm]
          cases hfd : de2.find? (fun p => p.1 == nm) with
          | none => rfl
          | some d =>
              have hbody : ∀ cc : Ctx,
                  SExpr.evalF de1 f cc d.2.body = SExpr.evalF de2 f cc d.2.body := fun cc =>
                ihf d.2.body (fun x hx => hcl nm hnm d ((hag nm hnm).trans hfd) x hx) cc
              simp only [hvals, hbody]
      | appFun nm as x _ _ =>
          intro hc c
          have hnm : nm ∈ S := hc nm (by simp [SExpr.appsOf])
          have hargs : ∀ a ∈ as, CallsWithin S a := by
            intro a ha y hy
            refine hc y ?_
            simp only [SExpr.appsOf, List.mem_cons, List.mem_append, List.mem_flatten,
              List.mem_map]
            exact Or.inr (Or.inl ⟨SExpr.appsOf a, ⟨a, ha, rfl⟩, hy⟩)
          have hxw : CallsWithin S x := by
            intro y hy
            refine hc y ?_
            simp only [SExpr.appsOf, List.mem_cons, List.mem_append]
            exact Or.inr (Or.inr hy)
          have hvals : as.map (fun a => SExpr.evalF de1 f c a)
              = as.map (fun a => SExpr.evalF de2 f c a) :=
            List.map_congr_left (fun a ha => ihf a (hargs a ha) c)
          have hxv : SExpr.evalF de1 f c x = SExpr.evalF de2 f c x := ihf x hxw c
          rw [evalF_appFun_unfold de1 f c nm as x, evalF_appFun_unfold de2 f c nm as x,
            hag nm hnm]
          cases hfd : de2.find? (fun p => p.1 == nm) with
          | none => rfl
          | some d =>
              have hbody : ∀ cc : Ctx,
                  SExpr.evalF de1 f cc d.2.body = SExpr.evalF de2 f cc d.2.body := fun cc =>
                ihf d.2.body (fun y hy => hcl nm hnm d ((hag nm hnm).trans hfd) y hy) cc
              simp only [hvals, hxv, hbody]


/-! ## §3 ⚠ ANTI-VACUITY — the hypotheses are INHABITED, and `DefAgreeOn` is LOAD-BEARING -/

/-- `dbl(x) = x + x`, plus a second entry the two tables DISAGREE on. -/
def deA : DefEnv :=
  [("dbl", { params := ["x"], body := SExpr.add (.var "x") (.var "x") }),
   ("other", { params := ["x"], body := SExpr.lit 1 })]

def deB : DefEnv :=
  [("dbl", { params := ["x"], body := SExpr.add (.var "x") (.var "x") }),
   ("other", { params := ["x"], body := SExpr.lit 99 })]

/-- ★ the two tables agree on `{dbl}` — exactly the situation two papers sharing one gadget are
    in: the shared `define` matches, everything around it does not. -/
theorem deA_deB_agree_on_dbl : DefAgreeOn deA deB ["dbl"] := by
  intro nm hnm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
  subst hnm
  rfl

theorem dbl_is_closed : DefClosedOn deA ["dbl"] := by
  intro nm hnm d hd x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
  subst hnm
  rw [show deA.find? (fun p => p.1 == "dbl")
      = some ("dbl", { params := ["x"], body := SExpr.add (.var "x") (.var "x") }) from rfl] at hd
  cases hd
  simp [SExpr.appsOf] at hx

theorem dbl_in_deA (c : Ctx) : SExpr.evalF deA 4 c (.app "dbl" [.lit 21]) = ((42 : Nat) : ℂ) := by
  rw [evalF_app_unfold deA 3 c "dbl" [SExpr.lit 21]]
  norm_num [deA, SExpr.evalF, Ctx.lookupVar]

theorem other_in_deA (c : Ctx) : SExpr.evalF deA 4 c (.app "other" [.lit 0]) = 1 := by
  rw [evalF_app_unfold deA 3 c "other" [SExpr.lit 0],
    show deA.find? (fun p => p.1 == "other")
      = some ("other", { params := ["x"], body := SExpr.lit 1 }) from rfl]
  norm_num [SExpr.evalF]

theorem other_in_deB (c : Ctx) : SExpr.evalF deB 4 c (.app "other" [.lit 0]) = 99 := by
  rw [evalF_app_unfold deB 3 c "other" [SExpr.lit 0],
    show deB.find? (fun p => p.1 == "other")
      = some ("other", { params := ["x"], body := SExpr.lit 99 }) from rfl]
  norm_num [SExpr.evalF]

/-- ⚠⚠ **THE CONGRUENCE IS NEITHER VACUOUS NOR TRIVIAL**: an expression that really CALLS `dbl`
    evaluates the same in both tables, and to the value `dbl` actually computes — not `0`, which
    is what a table miss or exhausted fuel would give. -/
theorem evalF_defEnv_congr_is_satisfiable (c : Ctx) :
    SExpr.evalF deA 4 c (.app "dbl" [.lit 21])
      = SExpr.evalF deB 4 c (.app "dbl" [.lit 21])
    ∧ SExpr.evalF deA 4 c (.app "dbl" [.lit 21]) = ((42 : Nat) : ℂ) :=
  ⟨evalF_defEnv_congr deA deB ["dbl"] deA_deB_agree_on_dbl dbl_is_closed 4 _
     (by intro x hx; simpa [SExpr.appsOf] using hx) c, dbl_in_deA c⟩

/-- ⚠⚠ **AND `DefAgreeOn` IS REALLY NEEDED** — at a name the two tables disagree on, the same
    expression evaluates to `1` against one and `99` against the other. -/
theorem evalF_defEnv_congr_needs_agreement (c : Ctx) :
    SExpr.evalF deA 4 c (.app "other" [.lit 0])
      ≠ SExpr.evalF deB 4 c (.app "other" [.lit 0]) := by
  rw [other_in_deA, other_in_deB]
  norm_num

end DefCongr

end FormalRV.QParamSpec.QParamSpec
