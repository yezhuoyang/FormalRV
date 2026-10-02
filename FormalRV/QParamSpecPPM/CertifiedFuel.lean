import FormalRV.QParamSpecPPM.CertifiedCompiler
import FormalRV.QParamSpecPPM.CertifiedContext
import FormalRV.QParamSpecPPM.SourceSequenceAssociation

/-! Fuel reuse for completed compilation. Target success is monotone; source reuse additionally
requires the existing groundness check, since source elaboration is not unconditionally stable. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedFuel

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM ScopedCalls
open CitedCallSemantics ContextualAllocation CertifiedPacket

private def Extends {α : Type} (x y : Option α) : Prop :=
  ∀ a, x = some a → y = some a

private theorem same {α : Type} (x : Option α) : Extends x x := fun _ h ↦ h

private theorem stepBind {α β : Type} {x y : Option α} {f g : α → Option β}
    (h : Extends x y) (k : ∀ a, Extends (f a) (g a)) :
    Extends (x.bind f) (y.bind g) := by
  intro b hb
  obtain ⟨a, ha, hab⟩ := Option.bind_eq_some_iff.mp hb
  exact Option.bind_eq_some_iff.mpr ⟨a, h a ha, k a b hab⟩

private theorem inlineStep (gs : PPMGadgetEnv) (fuel : Nat) :
    ∀ base am p, Extends (inlineAt gs fuel base am p) (inlineAt gs (fuel + 1) base am p) := by
  induction fuel with
  | zero => intro base am p out h; simp [inlineAt] at h
  | succ fuel ih =>
    intro base am p
    cases p with
    | app a b =>
      apply stepBind (ih base am a)
      rintro ⟨a', next, names⟩
      apply stepBind (ih next names b)
      rintro ⟨b', last, names'⟩
      exact same _
    | cond guard body =>
      apply stepBind (ih base am body)
      rintro ⟨out, next, names⟩
      exact same _
    | embed off body =>
      apply stepBind (ih base am (body.substEWithAvoid (off.freeVars []) []))
      rintro ⟨out, next, names⟩
      exact same _
    | ite guard a b =>
      apply stepBind (ih base am a)
      rintro ⟨a', next, names⟩
      apply stepBind (ih next am b)
      rintro ⟨b', last, names'⟩
      exact same _
    | forRange v lo hi body =>
      apply stepBind (ih (.lit 0) [] body)
      rintro ⟨counted, width, names⟩
      apply stepBind (same (loopFootprint v hi width))
      intro pitch
      cases loopLayoutOK v lo base pitch <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · exact same _
      · apply stepBind (ih (addIndex base (mulIndex (loopOrdinal v lo) pitch)) [] body)
        rintro ⟨out, next, names'⟩
        exact same _
    | forRangeH v lo hi body =>
      apply stepBind (ih (.lit 0) [] body)
      rintro ⟨counted, width, names⟩
      apply stepBind (same (loopFootprint v hi width))
      intro pitch
      cases loopLayoutOK v lo base pitch <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · exact same _
      · apply stepBind (ih (addIndex base (mulIndex (loopOrdinal v lo) pitch)) [] body)
        rintro ⟨out, next, names'⟩
        exact same _
    | forRangeDown v hi body =>
      apply stepBind (ih (.lit 0) [] body)
      rintro ⟨counted, width, names⟩
      apply stepBind (same (loopFootprint v hi width))
      intro pitch
      cases loopLayoutOK v (.lit 0) base pitch <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · exact same _
      · apply stepBind (ih (addIndex base (mulIndex (.var v) pitch)) [] body)
        rintro ⟨out, next, names'⟩
        exact same _
    | call name args place =>
      apply stepBind (same (gs.find? (fun g ↦ g.name == name)))
      intro g
      cases g.params.length != args.length <;> simp only [↓reduceIte]
      · apply stepBind (ih base []
          (g.body.substEWithAvoid (base.freeVars [] ++ place.freeVars []) (g.params.zip args)))
        rintro ⟨out, next, names⟩
        exact same _
      · exact same _
    | nop | meas _ _ | measP _ _ | frameP _ | prepMagic _ _
      | gate _ | rot _ | frameC _ | ppmRot _ _ _ _ | parityC _ _ _ _ _ => exact same _

theorem inline_mono {gs f g base am p out}
    (le : f ≤ g) (h : inlineAt gs f base am p = some out) :
    inlineAt gs g base am p = some out := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction n with
  | zero => exact h
  | succ n ih => exact inlineStep gs (f + n) base am p out ih

def loopFuel {gs f g cfg s0 r0 v lo hi body}
    (l : LoopLayout gs f cfg s0 r0 v lo hi body) (le : f ≤ g) :
    LoopLayout gs g cfg s0 r0 v lo hi body where
  counted := l.counted
  width := l.width
  countedNames := l.countedNames
  count := inline_mono le l.count
  pitch := l.pitch
  footprint := l.footprint
  hygiene := l.hygiene
  out := l.out
  bodyScope := l.bodyScope
  scope := inline_mono le l.scope
  bodyAfter := l.bodyAfter
  bodyCirc := l.bodyCirc
  recordLayout := l.recordLayout
  allocation := l.allocation

def downFuel {gs f g cfg s0 r0 v hi body}
    (l : DownLayout gs f cfg s0 r0 v hi body) (le : f ≤ g) :
    DownLayout gs g cfg s0 r0 v hi body where
  counted := l.counted
  width := l.width
  countedNames := l.countedNames
  count := inline_mono le l.count
  pitch := l.pitch
  footprint := l.footprint
  hygiene := l.hygiene
  out := l.out
  bodyScope := l.bodyScope
  scope := inline_mono le l.scope
  bodyAfter := l.bodyAfter
  bodyCirc := l.bodyCirc
  recordLayout := l.recordLayout
  allocation := l.allocation

theorem runs_succ {gs ae dim fuel cfg env s0 s1 r0 r1 p C}
    (h : Runs gs ae dim fuel cfg env s0 s1 r0 r1 p C) :
    Runs gs ae dim (fuel + 1) cfg env s0 s1 r0 r1 p C := by
  induction h with
  | region closed scope allocated =>
    exact .region closed (inline_mono (Nat.le_succ _) scope) allocated
  | app _ _ left right => exact .app left right
  | call lookup arity _ child => exact .call lookup arity child
  | embed _ child => exact .embed child
  | cond bound _ child => exact .cond bound child
  | ite _ _ left right => exact .ite left right
  | forRange F layout _ child =>
    exact .forRange F (loopFuel layout (Nat.le_succ _)) child
  | forRangeH F layout _ child =>
    exact .forRangeH F (loopFuel layout (Nat.le_succ _)) child
  | forRangeDown F layout _ child =>
    exact .forRangeDown F (downFuel layout (Nat.le_succ _)) child

theorem runs_mono {gs ae dim f g cfg env s0 s1 r0 r1 p C}
    (le : f ≤ g) (h : Runs gs ae dim f cfg env s0 s1 r0 r1 p C) :
    Runs gs ae dim g cfg env s0 s1 r0 r1 p C := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction n with
  | zero => exact h
  | succ n ih => exact runs_succ ih

def increase {ctx sf tf sf' tf' s0 r0 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target)
    (ground : FormalRV.QParam.groundAfter ctx.gs sf src = true)
    (sourceLe : sf ≤ sf') (targetLe : tf ≤ tf') :
    Certificate ctx sf' tf' s0 r0 off src target where
  packet := {
    after := c.packet.after
    records := c.packet.records
    lo := c.packet.lo
    hi := c.packet.hi
    bounds := c.packet.bounds
    conditions := c.packet.conditions
    isExact := c.packet.isExact
    error_zero := c.packet.error_zero
    produced := fun env admitted ↦ by
      obtain ⟨P, S, J, h⟩ := c.packet.produced env admitted
      exact ⟨P, S, J,
        (SourceSequenceAssociation.fuel_eq ground sourceLe).mp h.source,
        runs_mono targetLe h.target, h.region⟩ }
  out := c.out
  circ := c.circ
  width := c.width
  scope_eq := inline_mono targetLe c.scope_eq
  allocated := c.allocated
  width_eq := c.width_eq

def increaseGenerated {ctx rawGs sf src}
    (g : CertifiedCompiler.Generated ctx rawGs sf src) (sf' tf' : Nat)
    (ground : FormalRV.QParam.groundAfter ctx.gs sf src = true)
    (sourceLe : sf ≤ sf') (targetLe : ctx.tf ≤ tf') :
    CertifiedCompiler.Generated { ctx with tf := tf' } rawGs sf' src :=
  let c := increase (sf' := sf') (tf' := tf') g.certificate ground sourceLe targetLe
  { compiled := g.compiled
    library := g.library
    certificate := CertifiedContext.withDefaultFuel c tf' }

theorem increase_conditions {ctx sf tf sf' tf' s0 r0 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target) (ground sourceLe targetLe) :
    (increase (sf' := sf') (tf' := tf') c ground sourceLe targetLe).packet.conditions =
      c.packet.conditions := rfl

theorem increase_bounds {ctx sf tf sf' tf' s0 r0 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target) (ground sourceLe targetLe) :
    (increase (sf' := sf') (tf' := tf') c ground sourceLe targetLe).packet.bounds =
      c.packet.bounds := rfl

#verify_clean inline_mono
#verify_clean loopFuel
#verify_clean downFuel
#verify_clean runs_succ
#verify_clean runs_mono
#verify_clean increase
#verify_clean increaseGenerated
#verify_clean increase_conditions
#verify_clean increase_bounds

end FormalRV.QParamSpecPPM.CertifiedFuel
