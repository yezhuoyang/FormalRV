import FormalRV.QParamPPM.Ast
import FormalRV.PPM.Syntax.Program
import FormalRV.Compile.Execution.Preparation.PreparationExecution

/-!
# The programs on which the two meanings of `.qppm` are compared

A `.qppm` program has two meanings in this library: a channel on a register that holds data,
prepared resources and records (`Descent.Passes.groundDenote`, the first compiler's target), and an
instrument on logical wires with the records beside them (`Instrument.eval`, the second compiler's
source).  `link` walks an unrolled program and follows where the first meaning keeps each thing:

* `LinkSt.site`, `LinkSt.slot`: the next fresh resource wire and the next fresh record wire;
* `LinkSt.pm j`: the resource wire that holds the program's `anc[j]`;
* `LinkSt.rm k`: the record wire that holds the program's `m[k]`;
* `LinkSt.wr`: the program records `c[i]` written so far.

It succeeds when every wire an instruction uses is one of these, is distinct from the others, and
every record is written before it is read and at most once.  It refuses a request for a synthesised
rotation, a record parity, a negated guard and the nine-site `|AutoCCZ⟩` resource, which this
comparison does not cover.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open FormalRV.PPM.Prog (PKind PFactor PauliProduct)
open FormalRV.QParamPPM
open FormalRV.Compile.PreparationExecution (arity)

/-- Where the channel meaning puts its registers, and how many logical wires the instrument has.
Wires `[0, dc)` are program data, `[dc, D)` the program's records, `[ab, mb)` prepared resources,
`[mb, ma)` measurement records, `ma` the parity workspace. -/
structure Layout where
  dim : Nat
  lw : Nat
  dc : Nat
  D : Nat
  ab : Nat
  mb : Nat
  ma : Nat

/-- The regions are in order and fit. -/
structure Layout.OK (L : Layout) : Prop where
  data : L.dc ≤ L.lw
  records : L.dc ≤ L.D
  sites : L.D ≤ L.ab
  slots : L.ab ≤ L.mb
  parity : L.mb ≤ L.ma
  fits : L.ma < L.dim

/-- What the walk knows. -/
structure LinkSt where
  site : Nat := 0
  slot : Nat := 0
  pm : Nat → Option Nat := fun _ ↦ none
  rm : Nat → Option Nat := fun _ ↦ none
  wr : List Nat := []

variable (L : Layout)

/-- A factor's channel wire and logical wire, when both are defined. -/
def factorAt (st : LinkSt) (off : Nat) (f : PFactorS) : Option (Nat × Nat) :=
  match f.reg, f.qubit with
  | .q, .lit i => if off + i < L.dc then some (off + i, off + i) else none
  | .anc, .lit j =>
      match st.pm j with
      | some k => if L.dc + j < L.lw then some (L.ab + k, L.dc + j) else none
      | none => none
  | _, _ => none

/-- A Pauli product's factors, each with its channel wire and its logical wire. -/
def factorsAt (st : LinkSt) (off : Nat) (P : List PFactorS) : Option (List (PKind × Nat × Nat)) :=
  P.mapM fun f ↦ (factorAt L st off f).map fun w ↦ (f.kind, w)

/-- The Pauli product on channel wires. -/
def chanProduct (ws : List (PKind × Nat × Nat)) : PauliProduct := ws.map fun x ↦ ⟨x.2.1, x.1⟩

/-- The Pauli product on logical wires. -/
def logicalWords (ws : List (PKind × Nat × Nat)) : List (PKind × Nat) :=
  ws.map fun x ↦ (x.1, x.2.2)

/-- The factors resolve to distinct channel wires. -/
def resolve (st : LinkSt) (off : Nat) (P : List PFactorS) : Option (List (PKind × Nat × Nat)) :=
  (factorsAt L st off P).bind fun ws ↦
    if (ws.map fun x ↦ x.2.1).Nodup then some ws else none

/-- A program record that may be written now. -/
def fresh (st : LinkSt) (i : Nat) : Bool := decide (L.dc ≤ i ∧ i < L.D) && !st.wr.contains i

/-- The channel wire of a record that may be read now. -/
def guardWire (st : LinkSt) : CReg → Nat → Option Nat
  | .c, i => if L.dc ≤ i ∧ i < L.D then some i else none
  | .m, k => (st.rm k).map (L.mb + ·)

/-- After a guarded block a binding is kept only where the block left it alone. -/
def LinkSt.join (st st' : LinkSt) : LinkSt where
  site := st'.site
  slot := st'.slot
  pm := fun j ↦ if st'.pm j = st.pm j then st.pm j else none
  rm := fun k ↦ if st'.rm k = st.rm k then st.rm k else none
  wr := st'.wr

/-- A measurement into `m[k]`. -/
def LinkSt.record (st : LinkSt) (k : Nat) : LinkSt :=
  { st with slot := st.slot + 1, rm := fun j ↦ if j = k then some st.slot else st.rm j }

/-- A preparation of `n` wires on `anc[a], …`. -/
def LinkSt.prepare (st : LinkSt) (a n : Nat) : LinkSt :=
  { st with
    site := st.site + n
    slot := st.slot + n
    pm := fun j ↦ if a ≤ j ∧ j < a + n then some (st.site + (j - a)) else st.pm j }

/-- **The walk.** -/
def link : LinkSt → Nat → QParamPPMAST → Option LinkSt
  | st, _, .nop => some st
  | st, off, .app a b => (link st off a).bind fun st' ↦ link st' off b
  | st, off, .embed (.lit o) b => link st (off + o) b
  | st, off, .frameP P => (resolve L st off P).map fun _ ↦ st
  | st, off, .meas (.lit q) (.lit i) =>
      if off + q < L.dc ∧ fresh L st i = true then some { st with wr := i :: st.wr } else none
  | st, off, .measP P ⟨.lit i, .c⟩ =>
      if (resolve L st off P).isSome = true ∧ fresh L st i = true then
        some { st with wr := i :: st.wr } else none
  | st, off, .measP P ⟨.lit k, .m⟩ =>
      if (resolve L st off P).isSome = true ∧ L.mb + st.slot < L.ma then some (st.record k)
      else none
  | st, _, .prepMagic sp (.lit a) =>
      if L.dc + a + arity sp ≤ L.lw ∧ L.ab + st.site + arity sp ≤ L.mb ∧
          L.mb + st.slot + arity sp ≤ L.ma then some (st.prepare a (arity sp)) else none
  | st, off, .cond ⟨.lit g, r⟩ b =>
      (guardWire L st r g).bind fun _ ↦ (link st off b).map fun st' ↦ st.join st'
  | _, _, _ => none

/-! ## What the walk maintains -/

/-- Every binding points below the fresh wires and inside its region. -/
structure WF (st : LinkSt) : Prop where
  pm : ∀ j k, st.pm j = some k → k < st.site ∧ L.ab + k < L.mb
  rm : ∀ k w, st.rm k = some w → w < st.slot ∧ L.mb + w < L.ma

theorem wf_start : WF L {} := ⟨fun _ _ h ↦ by simp at h, fun _ _ h ↦ by simp at h⟩

/-- What a step does to the counters: they do not go back, and with no new site no `anc` binding
changed. -/
structure Grows (st st' : LinkSt) : Prop where
  site : st.site ≤ st'.site
  slot : st.slot ≤ st'.slot
  wr : ∀ i ∈ st.wr, i ∈ st'.wr
  pm : st'.site = st.site → st'.pm = st.pm

theorem Grows.refl (st : LinkSt) : Grows st st := ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ ↦ rfl⟩

theorem Grows.trans {a b c : LinkSt} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c :=
  ⟨h₁.site.trans h₂.site, h₁.slot.trans h₂.slot, fun i h ↦ h₂.wr i (h₁.wr i h), fun h ↦ by
    have hb : b.site = a.site := le_antisymm (h ▸ h₂.site) h₁.site
    rw [h₂.pm (h.trans hb.symm), h₁.pm hb]⟩

theorem arity_pos (sp : MagicSpecies) : 0 < arity sp := by cases sp <;> decide

theorem WF.prepare {st : LinkSt} (h : WF L st) (a n : Nat) (hs : L.ab + st.site + n ≤ L.mb) :
    WF L (st.prepare a n) := by
  refine ⟨fun j k hj ↦ ?_, fun k w hk ↦ ?_⟩
  · simp only [LinkSt.prepare] at hj ⊢
    split at hj
    · cases Option.some.inj hj; omega
    · have := h.pm j k hj; omega
  · have := h.rm k w hk
    exact ⟨by simp only [LinkSt.prepare]; omega, this.2⟩

theorem WF.record {st : LinkSt} (h : WF L st) (k : Nat) (hs : L.mb + st.slot < L.ma) :
    WF L (st.record k) := by
  refine ⟨h.pm, fun j w hj ↦ ?_⟩
  simp only [LinkSt.record] at hj ⊢
  split at hj
  · cases Option.some.inj hj; omega
  · have := h.rm j w hj; omega

/-- The walk keeps the bindings well formed and only moves forward. -/
theorem link_wf : ∀ (p : QParamPPMAST) (st : LinkSt) (off : Nat) (st' : LinkSt),
    link L st off p = some st' → WF L st → WF L st' ∧ Grows st st' := by
  intro p
  induction p with
  | nop => intro st off st' h hw; cases Option.some.inj h; exact ⟨hw, Grows.refl _⟩
  | app a b iha ihb =>
    intro st off st' h hw
    obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w1, g1⟩ := iha st off s1 h1 hw
    obtain ⟨w2, g2⟩ := ihb s1 off st' h2 w1
    exact ⟨w2, g1.trans g2⟩
  | embed o b ih =>
    intro st off st' h hw
    obtain ⟨n, rfl⟩ : ∃ n, o = .lit n := by
      cases o <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    exact ih st _ st' h hw
  | frameP P =>
    intro st off st' h hw
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hw, Grows.refl _⟩
  | meas q c =>
    intro st off st' h hw
    obtain ⟨n, rfl⟩ : ∃ n, q = .lit n := by
      cases q <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    obtain ⟨i, rfl⟩ : ∃ i, c = .lit i := by
      cases c <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    simp only [link] at h
    split at h
    · cases Option.some.inj h
      exact ⟨⟨hw.pm, hw.rm⟩, le_rfl, le_rfl, fun i hi ↦ List.mem_cons_of_mem _ hi, fun _ ↦ rfl⟩
    · simp at h
  | measP P d =>
    intro st off st' h hw
    obtain ⟨i, r⟩ := d
    obtain ⟨n, rfl⟩ : ∃ n, i = .lit n := by
      cases i <;> first | exact ⟨_, rfl⟩ | (cases r <;> simp [link] at h)
    cases r with
    | c =>
      simp only [link] at h
      split at h
      · cases Option.some.inj h
        exact ⟨⟨hw.pm, hw.rm⟩, le_rfl, le_rfl, fun i hi ↦ List.mem_cons_of_mem _ hi, fun _ ↦ rfl⟩
      · simp at h
    | m =>
      simp only [link] at h
      split at h
      · rename_i hc
        cases Option.some.inj h
        exact ⟨hw.record L _ hc.2, le_rfl, by simp [LinkSt.record], fun i hi ↦ hi, fun _ ↦ rfl⟩
      · simp at h
  | prepMagic sp a =>
    intro st off st' h hw
    obtain ⟨n, rfl⟩ : ∃ n, a = .lit n := by
      cases a <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    simp only [link] at h
    split at h
    · rename_i hc
      cases Option.some.inj h
      refine ⟨hw.prepare L _ _ hc.2.1, by simp [LinkSt.prepare], by simp [LinkSt.prepare],
        fun i hi ↦ hi, fun hs ↦ ?_⟩
      have := arity_pos sp
      simp only [LinkSt.prepare] at hs
      omega
    · simp at h
  | cond c b ih =>
    intro st off st' h hw
    obtain ⟨g, r⟩ := c
    obtain ⟨n, rfl⟩ : ∃ n, g = .lit n := by
      cases g <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    obtain ⟨w, hg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨w1, g1⟩ := ih st off s1 h1 hw
    refine ⟨⟨fun j k hj ↦ ?_, fun k w hk ↦ ?_⟩, g1.site, g1.slot, g1.wr, fun hs ↦ ?_⟩
    · simp only [LinkSt.join] at hj ⊢
      split at hj
      · have := hw.pm j k hj; have := g1.site; omega
      · simp at hj
    · simp only [LinkSt.join] at hk ⊢
      split at hk
      · have := hw.rm k w hk; have := g1.slot; omega
      · simp at hk
    · funext j
      simp only [LinkSt.join, g1.pm hs, ite_true]
  | _ => intro st off st' h _; simp [link] at h

/-! ## Reading a successful resolution -/

theorem factorAt_some {st : LinkSt} {off : Nat} {f : PFactorS} {w : Nat × Nat}
    (h : factorAt L st off f = some w) :
    (f.reg = .q ∧ ∃ i, f.qubit = .lit i ∧ off + i < L.dc ∧ w = (off + i, off + i)) ∨
      (f.reg = .anc ∧ ∃ j k, f.qubit = .lit j ∧ st.pm j = some k ∧ L.dc + j < L.lw ∧
        w = (L.ab + k, L.dc + j)) := by
  obtain ⟨q, kd, r⟩ := f
  cases r <;> cases q <;> simp only [factorAt] at h <;> try (simp at h; done)
  · split at h
    · rename_i i hi
      exact .inl ⟨rfl, _, rfl, hi, (Option.some.inj h).symm⟩
    · simp at h
  · split at h
    · rename_i k hk
      split at h
      · rename_i hj
        exact .inr ⟨rfl, _, k, rfl, hk, hj, (Option.some.inj h).symm⟩
      · simp at h
    · simp at h

theorem resolve_some {st : LinkSt} {off : Nat} {P : List PFactorS}
    {ws : List (PKind × Nat × Nat)} (h : resolve L st off P = some ws) :
    factorsAt L st off P = some ws ∧ (ws.map fun x ↦ x.2.1).Nodup := by
  obtain ⟨ws', h1, h2⟩ := Option.bind_eq_some_iff.mp h
  split at h2
  · rename_i hn
    cases Option.some.inj h2
    exact ⟨h1, hn⟩
  · simp at h2

/-- Every resolved factor comes from a factor of the program. -/
theorem factorsAt_forall₂ {st : LinkSt} {off : Nat} : ∀ {P : List PFactorS}
    {ws : List (PKind × Nat × Nat)}, factorsAt L st off P = some ws →
      List.Forall₂ (fun f x ↦ x.1 = f.kind ∧ factorAt L st off f = some x.2) P ws
  | [], ws, h => by
      simp only [factorsAt, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact .nil
  | f :: P, ws, h => by
      simp only [factorsAt, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xs, hxs, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact .cons ⟨rfl, hw⟩ (factorsAt_forall₂ hxs)

#verify_clean link_wf
#verify_clean factorsAt_forall₂

end FormalRV.Compile.Passes.Link
