/-
  FormalRV.QParamSpec.DefEnvCongr — **TWO `.prog` FILES, ONE PROOF.**

  `QParamCtxCongr` answers "same block, same table, different CONTEXTS".  This file answers the
  other half of what sharing a gadget between papers needs: **same expression, same context,
  different `DefEnv`s**.

  ★ THE POINT.  When two artifacts declare the same gadget — `Lookup.prog` and
  `GE2021.prog`'s `unaryQROMSegCoh`, `Gidney2025.prog` and `GE2021.prog`'s shared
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
import FormalRV.QParamSpec.QParam.QParamCtxCongr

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

/-! ## §4 ★★★★★★ THE LIFT — `Band` → `Writer` → `Ket` → `Assertion`

⚠⚠ **§2 IS NOT USABLE BY A ROW ON ITS OWN.**  A `specTriple` obligation never mentions
`SExpr.evalF`; it mentions `Assertion.toVec`, which goes through `Ket.denote`, `Writer.denote` and
`Band.wires` — and EVERY one of those carries the `DefEnv` down to the `evalF` calls buried in a
band bound, an amplitude or a written value.  So the congruence has to be lifted through the whole
stack before the transport can quote it.  This is the same shape `QParamCtxCongr` §5 has for the
CONTEXT, and deliberately so: the two are meant to be used together.

★ `appsOf` at each level is just the union of the `SExpr.appsOf` of the sub-expressions — the AST
has no other way to name a `define`. -/

def Band.appsOf : Band → List String
  | .range _ lo hi     => SExpr.appsOf lo ++ SExpr.appsOf hi
  | .strided _ lo hi s => SExpr.appsOf lo ++ (SExpr.appsOf hi ++ SExpr.appsOf s)
  | .one _ e           => SExpr.appsOf e
  | .mapped _ _ n p    => SExpr.appsOf n ++ SExpr.appsOf p

def Writer.appsOf : Writer → List String
  | .ketE e b     => SExpr.appsOf e ++ Band.appsOf b
  | .ketConst _ b => Band.appsOf b
  | .ketPlus b    => Band.appsOf b
  | .ketMinus b   => Band.appsOf b
  | .tensor l r   => Writer.appsOf l ++ Writer.appsOf r

def Ket.appsOf : Ket → List String
  | .w x             => Writer.appsOf x
  | .smul e k        => SExpr.appsOf e ++ Ket.appsOf k
  | .sum _ bd k      => SExpr.appsOf bd ++ Ket.appsOf k
  | .tensorIx _ bd k => SExpr.appsOf bd ++ Ket.appsOf k
  | .add l r         => Ket.appsOf l ++ Ket.appsOf r
  | .ampAt _ i       => SExpr.appsOf i

def Assertion.appsOf (a : Assertion) : List String := Ket.appsOf a.ket

/-- the two halves of an `++` hypothesis, so the arms below stay one line each. -/
theorem memL {S l r : List String} (h : ∀ x ∈ l ++ r, x ∈ S) : ∀ x ∈ l, x ∈ S :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem memR {S l r : List String} (h : ∀ x ∈ l ++ r, x ∈ S) : ∀ x ∈ r, x ∈ S :=
  fun x hx => h x (List.mem_append_right _ hx)

-- ⚠ these are bound EXPLICITLY on every theorem below, not by `variable`: a `variable` used only
-- inside a TACTIC proof is not auto-included, and the whole §4 proof is tactic-mode.
open FormalRV.QParamSpec.QParamSpec.Meaning

/-- ★★★★ **A BAND NAMES THE SAME WIRES.** -/
theorem band_wires_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) (c : Ctx) :
    ∀ b : Band, (∀ x ∈ Band.appsOf b, x ∈ S) → b.wires de1 fuel c = b.wires de2 fuel c := by
  have E := evalF_defEnv_congr de1 de2 S hag hcl fuel
  intro b hb
  cases b with
  | range sp lo hi =>
      simp only [Band.appsOf] at hb
      simp only [Band.wires, E lo (memL hb) c, E hi (memR hb) c]
  | strided sp lo hi st =>
      simp only [Band.appsOf] at hb
      simp only [Band.wires, E lo (memL hb) c, E hi (memL (memR hb)) c,
        E st (memR (memR hb)) c]
  | one sp e =>
      simp only [Band.appsOf] at hb
      simp only [Band.wires, E e hb c]
  | mapped sp v n p =>
      simp only [Band.appsOf] at hb
      simp only [Band.wires, E n (memL hb) c, E p (memR hb)]

/-- ★★★★ **AND SO DOES A WRITER.** -/
theorem writer_wires_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) (c : Ctx) :
    ∀ w : Writer, (∀ x ∈ Writer.appsOf w, x ∈ S) →
      Writer.wires de1 fuel c w = Writer.wires de2 fuel c w := by
  have B := band_wires_defEnv_congr de1 de2 S hag hcl fuel c
  intro w
  induction w with
  | ketE e b => intro h; simp only [Writer.appsOf] at h
                exact B b (memR h)
  | ketConst bit b => intro h; simp only [Writer.appsOf] at h
                      exact B b h
  | ketPlus b => intro h; simp only [Writer.appsOf] at h
                 exact B b h
  | ketMinus b => intro h; simp only [Writer.appsOf] at h
                  exact B b h
  | tensor l r ihl ihr =>
      intro h
      simp only [Writer.appsOf] at h
      simp only [Writer.wires, ihl (memL h), ihr (memR h)]

/-- ★★★★★ **A WRITER DENOTES THE SAME SUPERPOSITION.**  ⚠ the `.tensor` arm rewrites UNDER a
    `flatMap`'s lambda, which is why the induction hypothesis is stated for every `f`. -/
theorem writer_denote_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) (c : Ctx) :
    ∀ w : Writer, (∀ x ∈ Writer.appsOf w, x ∈ S) → ∀ f : BasisFn,
      Writer.denote de1 fuel c w f = Writer.denote de2 fuel c w f := by
  have B := band_wires_defEnv_congr de1 de2 S hag hcl fuel c
  have E := evalF_defEnv_congr de1 de2 S hag hcl fuel
  intro w
  induction w with
  | ketE e b =>
      intro h f
      simp only [Writer.appsOf] at h
      simp only [Writer.denote, B b (memR h), E e (memL h) c]
  | ketConst bit b =>
      intro h f
      simp only [Writer.appsOf] at h
      simp only [Writer.denote, B b h]
  | ketPlus b =>
      intro h f
      simp only [Writer.appsOf] at h
      simp only [Writer.denote, B b h]
  | ketMinus b =>
      intro h f
      simp only [Writer.appsOf] at h
      simp only [Writer.denote, B b h]
  | tensor l r ihl ihr =>
      intro h f
      simp only [Writer.appsOf] at h
      simp only [Writer.denote, ihl (memL h), ihr (memR h)]

/-- ★★★★★★ **AND SO DOES A KET** — the `Σ` and `⊗` arms change the CONTEXT as they go, so the
    statement is universally quantified over `c` and the induction carries it. -/
theorem ket_denote_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) :
    ∀ k : Ket, (∀ x ∈ Ket.appsOf k, x ∈ S) → ∀ (c : Ctx) (f : BasisFn),
      Ket.denote de1 fuel c k f = Ket.denote de2 fuel c k f := by
  have W := writer_denote_defEnv_congr de1 de2 S hag hcl fuel
  have E := evalF_defEnv_congr de1 de2 S hag hcl fuel
  intro k
  induction k with
  | w x =>
      intro h c f
      simp only [Ket.appsOf] at h
      simp only [Ket.denote, W c x h f]
  | smul e k ihk =>
      intro h c f
      simp only [Ket.appsOf] at h
      simp only [Ket.denote, E e (memL h) c, ihk (memR h) c f]
  | sum v bd k ihk =>
      intro h c f
      simp only [Ket.appsOf] at h
      simp only [Ket.denote, E bd (memL h) c, ihk (memR h)]
  | tensorIx v bd k ihk =>
      intro h c f
      simp only [Ket.appsOf] at h
      simp only [Ket.denote, E bd (memL h) c, ihk (memR h)]
  | add l r ihl ihr =>
      intro h c f
      simp only [Ket.appsOf] at h
      simp only [Ket.denote, ihl (memL h) c f, ihr (memR h) c f]
  | ampAt nm i =>
      intro h c f
      simp only [Ket.appsOf] at h
      simp only [Ket.denote, E i h c]

/-- ★★★★★★ **THE ONE A ROW ACTUALLY QUOTES.**  `Assertion.toVec` is what `specTriple`'s `assumes`
    and `ensures` are, so this is the statement that lets a proof about one artifact's assertion be
    a proof about another's. -/
theorem assertion_toVec_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) (c : Ctx) (dim : Nat) (a : Assertion)
    (h : ∀ x ∈ Assertion.appsOf a, x ∈ S) :
    Assertion.toVec de1 fuel c dim a = Assertion.toVec de2 fuel c dim a := by
  simp only [Assertion.toVec, Ket.toVec,
    ket_denote_defEnv_congr de1 de2 S hag hcl fuel a.ket h c (fun _ => false)]

/-! ## §5 ⚠ ANTI-VACUITY FOR THE LIFT — a band whose WIDTH is a `define` call

⚠⚠ **AN AGREEMENT AT `[]` WOULD PROVE NOTHING.**  Every arm of §4 would hold trivially if both
sides collapsed — a band whose bound misses the table denotes ZERO wires, and `[] = []` is not
evidence that the `DefEnv` was carried correctly.  So the witness pins the VALUE too: the band is
`q[0, dbl(3))`, its width is `6`, and a table MISS would have made it `[]`.

★ Note which table the second conjunct is about: `deB`.  The point of the congruence is that a row
proved against `deA` may be quoted against `deB`, so the witness reads the value out of the OTHER
table. -/

/-- `q[0, dbl(3))` — six wires, and only because `dbl` was found. -/
def bandCall : Band := .range .q (.lit 0) (.app "dbl" [.lit 3])

theorem bandCall_calls_dbl : ∀ x ∈ Band.appsOf bandCall, x ∈ ["dbl"] := by
  intro x hx
  simpa [bandCall, Band.appsOf, SExpr.appsOf] using hx

/-- ★★★ **THE LIFT MOVES A REAL VALUE.**  Same six wires under both tables — and six, not zero. -/
theorem band_wires_defEnv_congr_is_satisfiable (c : Ctx) :
    Band.wires deA 4 c bandCall = Band.wires deB 4 c bandCall
    ∧ Band.wires deB 4 c bandCall = [0, 1, 2, 3, 4, 5] := by
  refine ⟨band_wires_defEnv_congr deA deB ["dbl"] deA_deB_agree_on_dbl dbl_is_closed 4 c
    bandCall bandCall_calls_dbl, ?_⟩
  rw [show (4 : Nat) = 3 + 1 from rfl]
  simp only [bandCall, Band.wires, evalF_app_unfold deB 3 c "dbl" [SExpr.lit 3]]
  norm_num [deB, SExpr.evalF, Ctx.lookupVar, toN, toI]
  rfl

/-- ⚠⚠ **AND THE WIDTH IS NOT THE MISS.**  A band bound naming an ABSENT define denotes `0`
    silently — `[]` — so this is the control that says §4's agreement was not that. -/
theorem bandCall_is_not_the_miss (c : Ctx) :
    Band.wires deB 4 c (.range .q (.lit 0) (.app "absent" [.lit 3])) = [] := by
  have hmiss : deB.find? (fun p => p.1 == "absent") = none := by decide
  rw [show (4 : Nat) = 3 + 1 from rfl]
  simp only [Band.wires, evalF_app_unfold deB 3 c "absent" [SExpr.lit 3], hmiss]
  norm_num [toN, toI]

/-- ★★★ **AND THE LIFT REACHES THE WRITER'S OWN OUTPUT.**  `|0⟩_q[0, dbl(3))` clears six wires in
    both tables; under the miss it would clear none, so the basis functions genuinely differ. -/
theorem writer_denote_defEnv_congr_is_satisfiable (c : Ctx) (f : BasisFn) :
    Writer.denote deA 4 c (.ketConst false bandCall) f
      = Writer.denote deB 4 c (.ketConst false bandCall) f := by
  refine writer_denote_defEnv_congr deA deB ["dbl"] deA_deB_agree_on_dbl dbl_is_closed 4 c _ ?_ f
  intro x hx
  exact bandCall_calls_dbl x (by simpa [Writer.appsOf] using hx)

/-! ## §7 ★★★★★★ THE WHOLE OBLIGATION TRANSPORTS — `specTriple` under a change of `DefEnv`

The `DefEnv` twin of `QParamCtxCongr` §4d–§4e and of `RenameCongr` §6.  Same three plug points
(`underBinders`, `satisfiesWriter`, `satisfiesKetStab`), same shape.

⚠ THE `requires` COLUMN IS NOT HERE, AND THAT IS NOT AN OMISSION: `specTriple` reads `binders`,
`assumes` and `ensures` ONLY.  `requires` is `SpecBlock.pre`, a separate obligation. -/

open FormalRV.Framework
open Matrix
-- `asWriter_spec` is `QParamCtxCongr`'s, in its `CtxCongr` namespace.
open FormalRV.QParamSpec.QParamSpec.CtxCongr

def bindersAppsOf : List (String × Option SExpr) → List String
  | []                 => []
  | (_, some bd) :: bs => SExpr.appsOf bd ++ bindersAppsOf bs
  | (_, none) :: bs    => bindersAppsOf bs

def SpecBlock.appsOf (bl : SpecBlock) : List String :=
  bindersAppsOf bl.binders
    ++ ((bl.assumes.map Assertion.appsOf).getD [] ++ (bl.ensures.map Assertion.appsOf).getD [])

/-- ★★★★ **THE SAME KET NAMES THE SAME WIRES UNDER EITHER TABLE.** -/
theorem ket_wires_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) :
    ∀ (k : Ket), (∀ x ∈ Ket.appsOf k, x ∈ S) → ∀ c : Ctx,
      Ket.wires de1 fuel c k = Ket.wires de2 fuel c k := by
  have W := writer_wires_defEnv_congr de1 de2 S hag hcl fuel
  have E := evalF_defEnv_congr de1 de2 S hag hcl fuel
  intro k
  induction k with
  | w x =>
      intro h c
      simp only [Ket.appsOf] at h
      simp only [Ket.wires, W c x h]
  | smul e k ihk =>
      intro h c
      simp only [Ket.appsOf] at h
      simp only [Ket.wires, ihk (memR h) c]
  | sum v bd k ihk =>
      intro h c
      simp only [Ket.appsOf] at h
      simp only [Ket.wires, E bd (memL h) c, ihk (memR h)]
  | tensorIx v bd k ihk =>
      intro h c
      simp only [Ket.appsOf] at h
      simp only [Ket.wires, E bd (memL h) c, ihk (memR h)]
  | add l r ihl ihr =>
      intro h c
      simp only [Ket.appsOf] at h
      simp only [Ket.wires, ihl (memL h) c, ihr (memR h) c]
  | ampAt nm i =>
      intro _ _
      simp only [Ket.wires]

/-- ★★★★ **AND IS THE SAME PROJECTOR.** -/
theorem writer_proj_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) (dim : Nat) (c : Ctx) :
    ∀ (w : Writer), (∀ x ∈ Writer.appsOf w, x ∈ S) →
      Writer.proj de1 fuel c dim w = Writer.proj de2 fuel c dim w := by
  have B := band_wires_defEnv_congr de1 de2 S hag hcl fuel c
  have E := evalF_defEnv_congr de1 de2 S hag hcl fuel
  intro w
  induction w with
  | ketE e bd =>
      intro h
      simp only [Writer.appsOf] at h
      simp only [Writer.proj, B bd (memR h), E e (memL h) c]
  | ketConst bit bd =>
      intro h
      simp only [Writer.appsOf] at h
      simp only [Writer.proj, B bd h]
  | ketPlus bd =>
      intro h
      simp only [Writer.appsOf] at h
      simp only [Writer.proj, B bd h]
  | ketMinus bd =>
      intro h
      simp only [Writer.appsOf] at h
      simp only [Writer.proj, B bd h]
  | tensor l r ihl ihr =>
      intro h
      simp only [Writer.appsOf] at h
      simp only [Writer.proj, ihl (memL h), ihr (memR h)]

theorem ket_toVec_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) (dim : Nat) (k : Ket)
    (hk : ∀ x ∈ Ket.appsOf k, x ∈ S) (c : Ctx) :
    Ket.toVec de1 fuel c dim k = Ket.toVec de2 fuel c dim k := by
  simp only [Ket.toVec, ket_denote_defEnv_congr de1 de2 S hag hcl fuel k hk c (fun _ => false)]

theorem satisfiesWriter_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) (dim : Nat) (w : Writer)
    (hw : ∀ x ∈ Writer.appsOf w, x ∈ S) (c : Ctx) (ρ : DensityMat dim) :
    satisfiesWriter de1 fuel c dim w ρ ↔ satisfiesWriter de2 fuel c dim w ρ := by
  simp only [satisfiesWriter, writer_proj_defEnv_congr de1 de2 S hag hcl fuel dim c w hw]

theorem satisfiesKetStab_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) (dim : Nat) (k : Ket)
    (hk : ∀ x ∈ Ket.appsOf k, x ∈ S) (c : Ctx) (ρ : DensityMat dim) :
    satisfiesKetStab de1 fuel c dim k ρ ↔ satisfiesKetStab de2 fuel c dim k ρ := by
  simp only [satisfiesKetStab, ket_wires_defEnv_congr de1 de2 S hag hcl fuel k hk c,
    ket_toVec_defEnv_congr de1 de2 S hag hcl fuel dim k hk c]

theorem underBinders_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) :
    ∀ (bs : List (String × Option SExpr)), (∀ x ∈ bindersAppsOf bs, x ∈ S) →
      ∀ (k1 k2 : Ctx → Prop), (∀ d : Ctx, k1 d ↔ k2 d) → ∀ c : Ctx,
        (underBinders de1 fuel bs c k1 ↔ underBinders de2 fuel bs c k2) := by
  have E := evalF_defEnv_congr de1 de2 S hag hcl fuel
  intro bs
  induction bs with
  | nil => intro _ k1 k2 hk c; exact hk c
  | cons p t ih =>
      obtain ⟨v, ob⟩ := p
      cases ob with
      | some bd =>
          intro hb k1 k2 hk c
          simp only [bindersAppsOf] at hb
          simp only [underBinders, E bd (memL hb) c]
          exact forall_congr' (fun j => imp_congr Iff.rfl (ih (memR hb) k1 k2 hk _))
      | none =>
          intro hb k1 k2 hk c
          simp only [bindersAppsOf] at hb
          simp only [underBinders]
          exact forall_congr' (fun g => ih hb k1 k2 hk _)

/-- ★★★★★★★ **THE ROW TRANSPORTS.**  Two artifacts whose `define` tables agree on the names this
    block can reach impose the SAME obligation on the SAME circuit. -/
theorem specTriple_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) (bl : SpecBlock)
    (hbl : ∀ x ∈ SpecBlock.appsOf bl, x ∈ S) (dim : Nat) (C : BaseCom dim) (c : Ctx) :
    (specTriple bl de1 fuel c dim C ↔ specTriple bl de2 fuel c dim C) := by
  simp only [SpecBlock.appsOf] at hbl
  unfold specTriple
  refine underBinders_defEnv_congr de1 de2 S hag hcl fuel bl.binders (memL hbl) _ _ ?_ c
  intro d
  cases hpre : bl.assumes with
  | none => simp only [hpre]
  | some pre =>
      cases hpost : bl.ensures with
      | none => simp only [hpre, hpost]
      | some post =>
          have hpreV : ∀ x ∈ Assertion.appsOf pre, x ∈ S := by
            intro x hx; exact memL (memR hbl) x (by simpa [hpre] using hx)
          have hpostV : ∀ x ∈ Assertion.appsOf post, x ∈ S := by
            intro x hx; exact memR (memR hbl) x (by simpa [hpost] using hx)
          have hketV : ∀ x ∈ Ket.appsOf post.ket, x ∈ S := hpostV
          simp only [hpre, hpost,
            assertion_toVec_defEnv_congr de1 de2 S hag hcl fuel d dim pre hpreV]
          cases hw : Assertion.asWriter post with
          | some w =>
              have hkw : post.ket = Ket.w w := asWriter_spec hw
              have hwv : ∀ x ∈ Writer.appsOf w, x ∈ S := by
                rw [hkw] at hketV; simpa [Ket.appsOf] using hketV
              simp only [hw]
              exact satisfiesWriter_defEnv_congr de1 de2 S hag hcl fuel dim w hwv d _
          | none =>
              simp only [hw]
              exact satisfiesKetStab_defEnv_congr de1 de2 S hag hcl fuel dim post.ket hketV d _

end DefCongr

end FormalRV.QParamSpec.QParamSpec

/-! ## §6 AXIOM AUDIT -/

section AxiomAudit
open FormalRV.QParamSpec.QParamSpec.DefCongr

#print axioms evalF_defEnv_congr
#print axioms band_wires_defEnv_congr
#print axioms writer_wires_defEnv_congr
#print axioms writer_denote_defEnv_congr
#print axioms ket_denote_defEnv_congr
#print axioms assertion_toVec_defEnv_congr
#print axioms band_wires_defEnv_congr_is_satisfiable
#print axioms bandCall_is_not_the_miss

#print axioms ket_wires_defEnv_congr
#print axioms writer_proj_defEnv_congr
#print axioms satisfiesWriter_defEnv_congr
#print axioms satisfiesKetStab_defEnv_congr
#print axioms underBinders_defEnv_congr
#print axioms specTriple_defEnv_congr

end AxiomAudit

-- reparse-2026-08-29
