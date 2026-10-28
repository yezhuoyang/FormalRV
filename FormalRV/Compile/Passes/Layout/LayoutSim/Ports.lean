import FormalRV.Compile.Passes.Layout.LayoutSim.Records

/-!
# L5 simulation: port bindings and a preparation on the wiring

Port bindings: what a port entry asserts and hides, `PHolds` (every port binding not shadowed by a
newer entry holds), the soundness of `plookup` (`plookup_holds`), the frame rule `pholds_frame`,
and `PortsOK`: data wires carry themselves, the port bindings hold, and every live logical-ancilla
wire lies below the cursor. A preparation on the wiring: `pholds_prepend` and `portsOK_prep`
(after a preparation its fresh blocks carry the port's source wires).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords rvDatabase)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

variable {fam : String}
variable {width : Nat}

/-! ## §3b. Port bindings -/

variable {lw : Nat}

/-- The source slots a port entry shadows for older entries. -/
def PEntry.hides (env : Env) : PEntry → Nat → Prop
  | .bound s _, i => i = env.eval s
  | .barrier s, i => ∀ n, s = .lit n → i = n
  | .frozen s _, i => i = s
  | .mask s, i => i = env.eval s

/-- The slots a port slot expression may denote: its literal, or every slot. -/
def pcovers (s : IdxExpr) (i : Nat) : Prop := ∀ n, s = .lit n → i = n

def PCovered (W : List IdxExpr) (i : Nat) : Prop := ∃ w ∈ W, pcovers w i

/-- What one port binding asserts when its slot is not shadowed: the first logical wire of the
block it names carries the slot's source wire. -/
def PEntry.Asserts (env : Env) (dc k : Nat) (ω : Wiring lw lw) (H : Nat → Prop) : PEntry → Prop
  | .bound s patch => ¬ H (env.eval s) →
      ∃ (he : ancWire dc k (env.frame.logical + env.eval patch) 0 < lw) (hw : dc + env.eval s < lw),
        ω.src ⟨_, he⟩ = some ⟨_, hw⟩
  | .barrier _ => True
  | .frozen s b => ¬ H s →
      ∃ (he : ancWire dc k b 0 < lw) (hw : dc + s < lw), ω.src ⟨_, he⟩ = some ⟨_, hw⟩
  | .mask _ => True

/-- Every port binding not shadowed by a newer entry, nor hidden by `H`, holds. -/
def PHolds (env : Env) (dc k : Nat) (ω : Wiring lw lw) : (Nat → Prop) → List PEntry → Prop
  | _, [] => True
  | H, e :: rest => e.Asserts env dc k ω H ∧ PHolds env dc k ω (fun i ↦ H i ∨ e.hides env i) rest

theorem pholds_weaken (env : Env) (dc k : Nat) (ω : Wiring lw lw) :
    ∀ (ports : List PEntry) (H H' : Nat → Prop), (∀ i, H i → H' i) →
      PHolds env dc k ω H ports → PHolds env dc k ω H' ports
  | [], _, _, _, _ => trivial
  | .bound _ _ :: rest, _, _, hsub, ⟨h1, h2⟩ =>
      ⟨fun hn ↦ h1 (fun hm ↦ hn (hsub _ hm)),
        pholds_weaken env dc k ω rest _ _ (fun i hi ↦ hi.imp (hsub i) id) h2⟩
  | .barrier _ :: rest, _, _, hsub, ⟨_, h2⟩ =>
      ⟨trivial, pholds_weaken env dc k ω rest _ _ (fun i hi ↦ hi.imp (hsub i) id) h2⟩
  | .frozen _ _ :: rest, _, _, hsub, ⟨h1, h2⟩ =>
      ⟨fun hn ↦ h1 (fun hm ↦ hn (hsub _ hm)),
        pholds_weaken env dc k ω rest _ _ (fun i hi ↦ hi.imp (hsub i) id) h2⟩
  | .mask _ :: rest, _, _, hsub, ⟨_, h2⟩ =>
      ⟨trivial, pholds_weaken env dc k ω rest _ _ (fun i hi ↦ hi.imp (hsub i) id) h2⟩

theorem litDistinct_not_covers (env : Env) {a b : IdxExpr} (h : litDistinct a b = true) :
    ¬ pcovers a (env.eval b) := by
  unfold litDistinct at h
  split at h
  · rename_i x y
    simp only [bne_iff_ne, ne_eq] at h
    intro hc
    exact h ((hc x rfl).symm.trans (by rfl))
  · cases h

theorem PEntry.hides_covers (env : Env) {e : PEntry} {i : Nat} (h : e.hides env i) :
    pcovers e.slot i := by
  cases e with
  | bound s _ => intro n hn; simp only [PEntry.slot] at hn; subst hn; exact h
  | barrier s => exact h
  | frozen s _ => intro n hn; simp only [PEntry.slot] at hn; cases hn; exact h
  | mask s => intro n hn; simp only [PEntry.slot] at hn; subst hn; simpa [PEntry.hides] using h

/-- **`plookup` is sound**: the block it returns carries the slot's source wire. -/
theorem plookup_holds (env : Env) (dc k : Nat) (ω : Wiring lw lw) (e : IdxExpr) :
    ∀ (ports : List PEntry) (H : Nat → Prop) (patch : IdxExpr),
      plookup e ports = some patch → ¬ H (env.eval e) → PHolds env dc k ω H ports →
        ∃ (he : ancWire dc k (env.frame.logical + env.eval patch) 0 < lw)
          (hw : dc + env.eval e < lw), ω.src ⟨_, he⟩ = some ⟨_, hw⟩
  | [], _, _, h, _, _ => by cases h
  | .bound s patch' :: rest, H, patch, h, hn, ⟨h1, h2⟩ => by
      simp only [plookup] at h
      split at h
      · rename_i heq
        have hs := slotEq_sound env heq
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨he, hw, hsrc⟩ := h1 (hs ▸ hn)
        exact ⟨he, hs ▸ hw, by rw [hsrc]; congr 2; exact congrArg (dc + ·) hs⟩
      · split at h
        · rename_i _ hd
          refine plookup_holds env dc k ω e rest _ patch h ?_ h2
          rintro (hH | hh)
          · exact hn hH
          · exact pdistinct_sound env hd hh.symm
        · cases h
  | .barrier s :: rest, H, patch, h, hn, ⟨_, h2⟩ => by
      simp only [plookup] at h
      split at h
      · rename_i hd
        refine plookup_holds env dc k ω e rest _ patch h ?_ h2
        rintro (hH | hh)
        · exact hn hH
        · exact litDistinct_not_covers env hd hh
      · cases h
  | .mask s :: rest, H, patch, h, hn, ⟨_, h2⟩ => by
      simp only [plookup] at h
      split at h
      · rename_i hd
        refine plookup_holds env dc k ω e rest _ patch h ?_ h2
        rintro (hH | hh)
        · exact hn hH
        · exact pdistinct_sound env hd hh.symm
      · cases h

/-- Newer port entries only shadow. -/
theorem pholds_append (env : Env) (dc k : Nat) (ω : Wiring lw lw) (ports : List PEntry) :
    ∀ (pre : List PEntry) (H : Nat → Prop), PHolds env dc k ω H (pre ++ ports) →
      PHolds env dc k ω (fun i ↦ H i ∨ ∃ e ∈ pre, e.hides env i) ports
  | [], H, h => pholds_weaken env dc k ω ports H _ (fun i hi ↦ Or.inl hi) h
  | e :: pre, H, ⟨_, h⟩ => by
      refine pholds_weaken env dc k ω ports _ _ (fun i hi ↦ ?_)
        (pholds_append env dc k ω ports pre _ h)
      rcases hi with (hH | he) | ⟨e', he', hh⟩
      · exact Or.inl hH
      · exact Or.inr ⟨e, List.mem_cons_self .., he⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hh⟩

/-- A barrier prefix over `W` may hide what `W` covers. -/
theorem pholds_barriers (env : Env) (dc k : Nat) (ω : Wiring lw lw) (ports : List PEntry) :
    ∀ (W : List IdxExpr) (H₀ H : Nat → Prop), (∀ i, H i → H₀ i ∨ PCovered W i) →
      PHolds env dc k ω H ports → PHolds env dc k ω H₀ (W.map .barrier ++ ports)
  | [], H₀, H, hH, h => pholds_weaken env dc k ω ports _ _ (fun i hi ↦ by
      rcases hH i hi with h0 | ⟨_, hw, _⟩
      · exact h0
      · cases hw) h
  | w :: W, H₀, H, hH, h => ⟨trivial, pholds_barriers env dc k ω ports W _ H (fun i hi ↦ by
      rcases hH i hi with h0 | ⟨w', hw', hc⟩
      · exact Or.inl (Or.inl h0)
      · rcases List.mem_cons.mp hw' with rfl | hw'
        · exact Or.inl (Or.inr hc)
        · exact Or.inr ⟨w', hw', hc⟩) h⟩

/-- Port entries that assert nothing: barriers and masks. -/
def PEntry.Inert : PEntry → Prop
  | .barrier _ | .mask _ => True
  | _ => False

/-- An inert prefix may hide what `Mp` hides. -/
theorem pholds_inert (env : Env) (dc k : Nat) (ω : Wiring lw lw) (ports : List PEntry) :
    ∀ (Mp : List PEntry) (H₀ H : Nat → Prop), (∀ m ∈ Mp, m.Inert) →
      (∀ i, H i → H₀ i ∨ ∃ m ∈ Mp, m.hides env i) →
      PHolds env dc k ω H ports → PHolds env dc k ω H₀ (Mp ++ ports)
  | [], H₀, H, _, hH, h => pholds_weaken env dc k ω ports _ _ (fun i hi ↦ by
      rcases hH i hi with h0 | ⟨_, hm, _⟩
      · exact h0
      · cases hm) h
  | m :: Mp, H₀, H, hin, hH, h => by
      refine ⟨?_, pholds_inert env dc k ω ports Mp _ H
        (fun m' hm' ↦ hin m' (List.mem_cons_of_mem _ hm')) (fun i hi ↦ ?_) h⟩
      · have hm := hin m (List.mem_cons_self ..)
        cases m with
        | barrier _ => trivial
        | mask _ => trivial
        | bound _ _ => exact (hm : False).elim
        | frozen _ _ => exact (hm : False).elim
      · rcases hH i hi with h0 | ⟨m', hm', hh⟩
        · exact Or.inl (Or.inl h0)
        · rcases List.mem_cons.mp hm' with rfl | hm'
          · exact Or.inl (Or.inr hh)
          · exact Or.inr ⟨m', hm', hh⟩

theorem PEntry.hides_congr {env env' : Env} {e : PEntry} (h : EnvAgreeOn e.freeVars env env') :
    e.hides env' = e.hides env := by
  cases e with
  | bound s patch =>
      have hi : env'.eval s = env.eval s := h.eval (fun x hx ↦ by simp [PEntry.freeVars, hx])
      funext i
      simp only [PEntry.hides, hi]
  | barrier s => rfl
  | frozen _ _ => rfl
  | mask s =>
      have hi : env'.eval s = env.eval s := h.eval (fun x hx ↦ by simp [PEntry.freeVars, hx])
      funext i
      simp only [PEntry.hides, hi]

theorem pagreeOn_cons {env env' : Env} {e : PEntry} {rest : List PEntry}
    (h : EnvAgreeOn ((e :: rest).flatMap PEntry.freeVars) env env') :
    EnvAgreeOn e.freeVars env env' ∧ EnvAgreeOn (rest.flatMap PEntry.freeVars) env env' :=
  ⟨h.mono (fun x hx ↦ by simp only [List.flatMap_cons, List.mem_append]; exact Or.inl hx),
    h.mono (fun x hx ↦ by simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hx)⟩

/-- Port bindings mean the same in environments agreeing on their names. -/
theorem pholds_congr {env env' : Env} (dc k : Nat) (ω : Wiring lw lw) :
    ∀ (ports : List PEntry) (H : Nat → Prop),
      EnvAgreeOn (ports.flatMap PEntry.freeVars) env env' →
        PHolds env dc k ω H ports → PHolds env' dc k ω H ports
  | [], _, _, _ => trivial
  | e :: rest, H, hag, ⟨h1, h2⟩ => by
      obtain ⟨hag1, hag2⟩ := pagreeOn_cons hag
      refine ⟨?_, ?_⟩
      · cases e with
        | bound s patch =>
            have hs : env'.eval s = env.eval s :=
              hag1.eval (fun x hx ↦ by simp [PEntry.freeVars, hx])
            have hp : env'.eval patch = env.eval patch :=
              hag1.eval (fun x hx ↦ by simp [PEntry.freeVars, hx])
            show ¬ H (env'.eval s) → _
            rw [hs, hp, hag1.frame]
            exact h1
        | barrier s => trivial
        | frozen s b => exact h1
        | mask s => trivial
      · rw [PEntry.hides_congr hag1]
        exact pholds_congr dc k ω rest _ hag2 h2

/-- A wiring change that keeps every carrier outside `S` keeps every binding not hidden by
`S`. -/
theorem pholds_frame (env : Env) (dc k : Nat) (ω ω' : Wiring lw lw) (S : Nat → Prop)
    (hω : ∀ e w, ω.src e = some w → ¬ S (w.val - dc) → ω'.src e = some w) :
    ∀ (ports : List PEntry) (H : Nat → Prop),
      PHolds env dc k ω H ports → PHolds env dc k ω' (fun i ↦ H i ∨ S i) ports
  | [], _, _ => trivial
  | .bound s patch :: rest, H, ⟨h1, h2⟩ => by
      refine ⟨fun hn ↦ ?_, pholds_weaken env dc k ω' rest _ _ ?_
        (pholds_frame env dc k ω ω' S hω rest _ h2)⟩
      · obtain ⟨he, hw, hsrc⟩ := h1 (fun h ↦ hn (Or.inl h))
        refine ⟨he, hw, hω _ _ hsrc ?_⟩
        simp only [Nat.add_sub_cancel_left]
        exact fun h ↦ hn (Or.inr h)
      · intro i hi
        rcases hi with (hH | hh) | hS
        · exact Or.inl (Or.inl hH)
        · exact Or.inr hh
        · exact Or.inl (Or.inr hS)
  | .barrier s :: rest, H, ⟨_, h2⟩ => by
      refine ⟨trivial, pholds_weaken env dc k ω' rest _ _ ?_
        (pholds_frame env dc k ω ω' S hω rest _ h2)⟩
      intro i hi
      rcases hi with (hH | hh) | hS
      · exact Or.inl (Or.inl hH)
      · exact Or.inr hh
      · exact Or.inl (Or.inr hS)
  | .frozen s b :: rest, H, ⟨h1, h2⟩ => by
      refine ⟨fun hn ↦ ?_, pholds_weaken env dc k ω' rest _ _ ?_
        (pholds_frame env dc k ω ω' S hω rest _ h2)⟩
      · obtain ⟨he, hw, hsrc⟩ := h1 (fun h ↦ hn (Or.inl h))
        refine ⟨he, hw, hω _ _ hsrc ?_⟩
        simp only [Nat.add_sub_cancel_left]
        exact fun h ↦ hn (Or.inr h)
      · intro i hi
        rcases hi with (hH | hh) | hS
        · exact Or.inl (Or.inl hH)
        · exact Or.inr hh
        · exact Or.inl (Or.inr hS)
  | .mask s :: rest, H, ⟨_, h2⟩ => by
      refine ⟨trivial, pholds_weaken env dc k ω' rest _ _ ?_
        (pholds_frame env dc k ω ω' S hω rest _ h2)⟩
      intro i hi
      rcases hi with (hH | hh) | hS
      · exact Or.inl (Or.inl hH)
      · exact Or.inr hh
      · exact Or.inl (Or.inr hS)

/-- Every live logical-ancilla wire lies below the first wire of block `c`. -/
def LiveBelow (dc k : Nat) (ω : Wiring lw lw) (c : Nat) : Prop :=
  ∀ e : Fin lw, dc ≤ e.val → (ω.src e).isSome → e.val < ancWire dc k c 0

theorem LiveBelow.mono {dc k : Nat} {ω : Wiring lw lw} {c c' : Nat} (h : LiveBelow dc k ω c)
    (hc : c ≤ c') : LiveBelow dc k ω c' := by
  intro e he hs
  have := h e he hs
  simp only [ancWire] at this ⊢
  have : c * k ≤ c' * k := Nat.mul_le_mul_right k hc
  omega

/-- **Ports and the wiring agree**: data wires carry themselves, the port bindings hold, and the
logical-ancilla wires at or past the cursor are free. -/
structure PortsOK (dc k : Nat) (env : Env) (Γ : LState) (ω : Wiring lw lw) : Prop where
  lfam : env.logicalFamily = "LogicalAncilla"
  data : ∀ (w : Nat) (hw : w < lw), w < dc → ω.src ⟨w, hw⟩ = some ⟨w, hw⟩
  holds : PHolds env dc k ω (fun _ ↦ False) Γ.ports
  below : LiveBelow dc k ω (env.frame.logical + env.eval Γ.cur.logical)


/-- **A request's words, both sides.**  The source words of a request resolved against the port
bindings, and the extended words of its target, are related by the wiring. -/
theorem portTarget_words {dc k : Nat} {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    {Γ : LState} {ω : Wiring lw lw} (hP : PortsOK dc k env Γ ω) :
    ∀ (ops : List Operand) (target : LTarget) (words : List Word),
      portTarget fam Γ.ports ops = some target → opsFree ops = true →
      vWords dc lw k vctx ops = some words →
      ∃ words2, groundWords dc lw k (env.target target) = some words2 ∧ ω.WordsRel words2 words ∧
        ∀ f ∈ target, f.lfam = fam ∨ f.lfam = "LogicalAncilla"
  | [], target, words, ht, _, hw => by
      cases ht
      obtain rfl : ([] : List Word) = words := by simpa [vWords] using hw
      exact ⟨[], rfl, .nil, by simp⟩
  | .data f :: ops, target, words, ht, hfree, hw => by
      simp only [portTarget] at ht
      split at ht
      · rename_i hff
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp ht
        simp only [opsFree, Bool.and_eq_true] at hfree
        obtain ⟨⟨hp, hl⟩, hops⟩ := hfree
        simp only [vWords, List.mapM_cons] at hw
        cases hw1 : vWord dc lw k vctx (.data f) with
        | none => simp [hw1] at hw
        | some u =>
          cases hw2 : (ops.mapM (vWord dc lw k vctx)) with
          | none => simp [hw1, hw2] at hw
          | some us =>
            obtain rfl : u :: us = words := by simpa [hw1, hw2] using hw
            obtain ⟨ws2, hws2, hrel, hfam⟩ := portTarget_words hA hP ops rest us hrest hops hw2
            have hne : fam ≠ "LogicalAncilla" := hP.lfam ▸ hA.family
            simp only [vWord] at hw1
            split at hw1
            · rename_i hbound
              simp only [Option.some.injEq] at hw1
              subst hw1
              have hg : env.ground f = (f.lfam, vctx.eval f.patch, vctx.eval f.logical, f.lkind) := by
                simp only [Env.ground, hff, if_neg hA.family, Nat.zero_add,
                  hA.eval hp, hA.eval hl]
              refine ⟨(f.lkind, vctx.eval f.patch * k + vctx.eval f.logical) :: ws2, ?_,
                .cons ⟨rfl, hbound.1, hbound.1, hP.data _ hbound.1 hbound.2⟩ hrel, ?_⟩
              · simp only [Env.target, List.map_cons, groundWords, List.mapM_cons, hg]
                simp only [Env.target, groundWords] at hws2
                rw [hws2]
                simp [groundWord, hff, hne, hbound]
              · intro g hg'
                rcases List.mem_cons.mp hg' with rfl | hg'
                · exact Or.inl hff
                · exact hfam g hg'
            · cases hw1
      · cases ht
  | .port e kind :: ops, target, words, ht, hfree, hw => by
      simp only [portTarget] at ht
      split at ht
      · rename_i patch hpl
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp ht
        simp only [opsFree, Bool.and_eq_true] at hfree
        obtain ⟨he, hops⟩ := hfree
        simp only [vWords, List.mapM_cons] at hw
        cases hw1 : vWord dc lw k vctx (.port e kind) with
        | none => simp [hw1] at hw
        | some u =>
          cases hw2 : (ops.mapM (vWord dc lw k vctx)) with
          | none => simp [hw1, hw2] at hw
          | some us =>
            obtain rfl : u :: us = words := by simpa [hw1, hw2] using hw
            obtain ⟨ws2, hws2, hrel, hfam⟩ := portTarget_words hA hP ops rest us hrest hops hw2
            obtain ⟨hanc, hsw, hsrc⟩ := plookup_holds env dc k ω e Γ.ports _ patch hpl
              (fun h ↦ h) hP.holds
            simp only [vWord] at hw1
            split at hw1
            · simp only [Option.some.injEq] at hw1
              subst hw1
              have hev : env.eval e = vctx.eval e := hA.eval he
              have hg : env.ground ⟨"LogicalAncilla", patch, .lit 0, kind, 0⟩ =
                  ("LogicalAncilla", env.frame.logical + env.eval patch, 0, kind) := by
                simp [Env.ground, hP.lfam]
              have hsw' : dc + vctx.eval e < lw := hev ▸ hsw
              have hsrc' : ω.src ⟨ancWire dc k (env.frame.logical + env.eval patch) 0, hanc⟩ =
                  some ⟨dc + vctx.eval e, hsw'⟩ := by
                rw [hsrc]; exact congrArg some (Fin.ext (by simp [hev]))
              refine ⟨(kind, ancWire dc k (env.frame.logical + env.eval patch) 0) :: ws2, ?_,
                .cons ⟨rfl, hanc, hsw', hsrc'⟩ hrel, ?_⟩
              · simp only [Env.target, List.map_cons, groundWords, List.mapM_cons, hg]
                simp only [Env.target, groundWords] at hws2
                rw [hws2]
                simp [groundWord, hanc]
              · intro g hg'
                rcases List.mem_cons.mp hg' with rfl | hg'
                · exact Or.inr rfl
                · exact hfam g hg'
            · cases hw1
      · cases ht


/-! ## §3c. A preparation, on the wiring -/

theorem eval_portSlot (env : Env) (slot : IdxExpr) (i : Nat) :
    env.eval (portSlot slot i) = env.eval slot + i := by
  unfold portSlot
  split
  · rfl
  · split
    · rename_i h; subst h; rfl
    · rfl

/-- New bindings whose assertions hold outright go on top of bindings that hold under what they
hide. -/
theorem pholds_prepend (env : Env) (dc k : Nat) (ω : Wiring lw lw) (rest : List PEntry) :
    ∀ (pre : List PEntry) (H : Nat → Prop), (∀ e ∈ pre, ∀ H', e.Asserts env dc k ω H') →
      PHolds env dc k ω (fun i ↦ H i ∨ ∃ e ∈ pre, e.hides env i) rest →
        PHolds env dc k ω H (pre ++ rest)
  | [], H, _, h => pholds_weaken env dc k ω rest _ _ (fun i hi ↦ by
      rcases hi with hH | ⟨_, he, _⟩
      · exact hH
      · cases he) h
  | e :: pre, H, hpre, h => by
      refine ⟨hpre e (List.mem_cons_self ..) H, pholds_prepend env dc k ω rest pre _
        (fun e' he' ↦ hpre e' (List.mem_cons_of_mem _ he')) ?_⟩
      refine pholds_weaken env dc k ω rest _ _ (fun i hi ↦ ?_) h
      rcases hi with hH | ⟨e', he', hh⟩
      · exact Or.inl (Or.inl hH)
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact Or.inl (Or.inr hh)
        · exact Or.inr ⟨e', he', hh⟩

/-- **After a preparation**: its fresh blocks carry the port's source wires, the old carriers of
those wires die, and every other binding survives. -/
theorem portsOK_prep {dc k : Nat} (hk : 0 < k) {env : Env} {Γ : LState} {ω : Wiring lw lw}
    (hP : PortsOK dc k env Γ ω) (sp : FormalRV.QParamPPM.MagicSpecies) (slot : IdxExpr)
    (W2 W : Fin (arity sp) → Fin lw)
    (hW2 : ∀ t, (W2 t).val = ancWire dc k (env.frame.logical + env.eval Γ.cur.logical + t) 0)
    (hW : ∀ t, (W t).val = dc + env.eval slot + t) :
    ∃ (_ : Function.Injective W2) (i1 : Function.Injective W) (_ : ∀ t, ω.src (W2 t) = none),
      PortsOK dc k env (Γ.afterPrep sp slot) (ω.rebind W2 W i1) := by
  set b := env.frame.logical + env.eval Γ.cur.logical with hbdef
  have i2 : Function.Injective W2 := by
    intro s t h
    have := congrArg Fin.val h
    rw [hW2, hW2] at this
    simp only [ancWire] at this
    have : (b + s) * k = (b + t) * k := by omega
    exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_right hk this; omega)
  have i1 : Function.Injective W := by
    intro s t h
    have := congrArg Fin.val h
    rw [hW, hW] at this
    exact Fin.ext (by omega)
  have hW2ge : ∀ t, ancWire dc k b 0 ≤ (W2 t).val := by
    intro t
    rw [hW2]
    simp only [ancWire]
    have : b * k ≤ (b + t) * k := Nat.mul_le_mul_right k (Nat.le_add_right _ _)
    omega
  have hfresh : ∀ t, ω.src (W2 t) = none := by
    intro t
    cases h : ω.src (W2 t) with
    | none => rfl
    | some w =>
        exfalso
        have hdc : dc ≤ (W2 t).val := by
          have := hW2ge t; simp only [ancWire] at this; omega
        have h1 := hP.below (W2 t) hdc (by simp [h])
        rw [← hbdef] at h1
        have := hW2ge t
        omega
  refine ⟨i2, i1, hfresh, ?_⟩
  have hsrc : ∀ e, (ω.rebind W2 W i1).src e = ω.rebindSrc W2 W e := fun _ ↦ rfl
  -- every source wire of the port lies at or past the data capacity
  have hWdc : ∀ t, dc ≤ (W t).val := fun t ↦ by rw [hW]; omega
  refine ⟨hP.lfam, ?_, ?_, ?_⟩
  · -- data wires still carry themselves
    intro w hw hwdc
    rw [hsrc]
    have hpo : WireView.portOf W2 ⟨w, hw⟩ = none := by
      cases h : WireView.portOf W2 ⟨w, hw⟩ with
      | none => rfl
      | some t =>
          exfalso
          have := congrArg Fin.val (WireView.portOf_some h)
          have := hW2ge t
          simp only [ancWire] at *
          omega
    simp only [Wiring.rebindSrc, hpo]
    rw [Wiring.killSrcs_src, hP.data w hw hwdc]
    have : (⟨w, hw⟩ : Fin lw) ∉ List.ofFn W := by
      simp only [List.mem_ofFn, not_exists]
      intro t ht
      have := congrArg Fin.val ht
      have := hWdc t
      simp only at *
      omega
    simp [this]
  · -- the new bindings hold outright; the old ones hold except where the port hides them
    simp only [LState.afterPrep]
    refine pholds_prepend env dc k _ Γ.ports _ _ ?_ ?_
    · intro e he H'
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨i, hi, rfl⟩ := he
      intro _
      have hport := ω.rebind_src_port i2 i1 ⟨i, hi⟩
      have hlo : ancWire dc k (env.frame.logical + env.eval (.add Γ.cur.logical (.lit i))) 0 =
          (W2 ⟨i, hi⟩).val := by
        rw [hW2]; simp only [Env.eval_add, Env.eval_lit, ancWire]; ring
      have hw : dc + env.eval (portSlot slot i) = (W ⟨i, hi⟩).val := by
        rw [hW, eval_portSlot]; ring
      refine ⟨hlo ▸ (W2 ⟨i, hi⟩).isLt, hw ▸ (W ⟨i, hi⟩).isLt, ?_⟩
      have h1 : (⟨ancWire dc k (env.frame.logical + env.eval (.add Γ.cur.logical (.lit i))) 0,
          hlo ▸ (W2 ⟨i, hi⟩).isLt⟩ : Fin lw) = W2 ⟨i, hi⟩ := Fin.ext hlo
      have h2 : (⟨dc + env.eval (portSlot slot i), hw ▸ (W ⟨i, hi⟩).isLt⟩ : Fin lw) = W ⟨i, hi⟩ :=
        Fin.ext hw
      rw [h1, h2]
      exact hport
    · refine pholds_weaken env dc k _ Γ.ports _ _ ?_
        (pholds_frame env dc k ω (ω.rebind W2 W i1)
          (fun i ↦ ∃ j, j < arity sp ∧ i = env.eval slot + j) ?_ Γ.ports _ hP.holds)
      · intro i hi
        rcases hi with hF | ⟨j, hj, rfl⟩
        · exact hF.elim
        · refine Or.inr ⟨.bound (portSlot slot j) (.add Γ.cur.logical (.lit j)), ?_, ?_⟩
          · simp only [List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩
          · simp only [PEntry.hides, eval_portSlot]
      · intro e w he hnS
        rw [hsrc]
        have hpo : WireView.portOf W2 e = none := by
          cases h : WireView.portOf W2 e with
          | none => rfl
          | some t =>
              exfalso
              have := WireView.portOf_some h
              rw [← this, hfresh t] at he
              cases he
        simp only [Wiring.rebindSrc, hpo]
        rw [Wiring.killSrcs_src, he]
        have : w ∉ List.ofFn W := by
          simp only [List.mem_ofFn, not_exists]
          intro t ht
          apply hnS
          refine ⟨t, t.isLt, ?_⟩
          have := congrArg Fin.val ht
          rw [hW] at this
          omega
        simp [this]
  · -- the live logical-ancilla wires lie below the new cursor
    intro e he hs
    rw [hsrc] at hs
    simp only [LState.afterPrep, Env.eval_add, Env.eval_lit]
    cases h : WireView.portOf W2 e with
    | some t =>
        have := WireView.portOf_some h
        rw [← this, hW2]
        simp only [ancWire]
        have : (b + t) * k < (b + arity sp) * k :=
          Nat.mul_lt_mul_of_pos_right (by have := t.isLt; omega) hk
        have hb' : env.frame.logical + (env.eval Γ.cur.logical + arity sp) = b + arity sp := by
          simp only [b]; ring
        rw [hb']
        omega
    | none =>
        simp only [Wiring.rebindSrc, h] at hs
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
        have hlive := (ω.killSrcs_src_some hv).2
        have := hP.below e he (by simp [hlive])
        simp only [ancWire] at this ⊢
        have : (env.frame.logical + env.eval Γ.cur.logical) * k ≤
            (env.frame.logical + (env.eval Γ.cur.logical + arity sp)) * k :=
          Nat.mul_le_mul_right k (by omega)
        omega

end FormalRV.Compile.Passes.Layout
