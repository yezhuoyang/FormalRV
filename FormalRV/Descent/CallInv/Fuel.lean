import FormalRV.Descent.PPMCompile
import FormalRV.Contract.Instances.CircSyntax
import FormalRV.Shor.Program.ShorFull
import FormalRV.Verifier.ProofGate

/-!
# How much fuel a call needs

What it means for the fuel of an elaboration to be enough, why more fuel changes nothing, and a
sufficient bound for an environment whose calls are stratified. `CallInv` gives the meaning of an
inlined call and the inverse of a circuit.
-/

namespace FormalRV.Descent.CallInv

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.QParam.GateLang
open FormalRV.Shor.Program.Gadgets (shorGadgets)
open FormalRV.Shor.Program (shorProgram)

/-! ## §1. Fuel — what "enough" means, and why it is stable.

`Circ.expand genv fuel` is `expand1` iterated `fuel` times.  Three facts pin down the fuel
story completely, and none of them needs to know anything about the environment:

  * `expand1_id` — `expand1` is the identity on a call-free program (it only rewrites `call`);
  * `expand_add` — fuel composes;
  * `expand_stable` — therefore, once the result is call-free, extra fuel changes nothing.

Together: "enough fuel" is the decidable predicate `(expand genv fuel c).hasCall = false`, and
above the threshold the inlined program — hence its meaning, its cost, and its compilation — is
a well-defined function of the source alone. -/

/-- `expand1` only rewrites `call` nodes, so on a call-free program it is the identity.
**This is the whole reason fuel is monotone.** -/
theorem expand1_id (genv : GadgetEnv) : ∀ (c : Circ), c.hasCall = false → c.expand1 genv = c := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => intro _; rfl
  | call n args => intro h; simp [Circ.hasCall] at h
  | cif c b ih => intro h; simp only [Circ.hasCall] at h; simp [Circ.expand1, ih h]
  | cifPar v n c q b ih => intro h; simp only [Circ.hasCall] at h; simp [Circ.expand1, ih h]
  | ctrl c b ih => intro h; simp only [Circ.hasCall] at h; simp [Circ.expand1, ih h]
  | embed o b ih => intro h; simp only [Circ.hasCall] at h; simp [Circ.expand1, ih h]
  | ite p a b iha ihb =>
      intro h; simp only [Circ.hasCall, Bool.or_eq_false_iff] at h
      simp [Circ.expand1, iha h.1, ihb h.2]
  | seq a b iha ihb =>
      intro h; simp only [Circ.hasCall, Bool.or_eq_false_iff] at h
      simp [Circ.expand1, iha h.1, ihb h.2]
  | forRange v lo hi b ih => intro h; simp only [Circ.hasCall] at h; simp [Circ.expand1, ih h]
  | forRangeH v lo hi b ih => intro h; simp only [Circ.hasCall] at h; simp [Circ.expand1, ih h]
  | forRangeDown v hi b ih => intro h; simp only [Circ.hasCall] at h; simp [Circ.expand1, ih h]

/-- Iterating the identity is the identity. -/
theorem expand_id (genv : GadgetEnv) : ∀ (fuel : Nat) (c : Circ), c.hasCall = false →
    Circ.expand genv fuel c = c := by
  intro fuel
  induction fuel with
  | zero => intro c _; rfl
  | succ f ih => intro c h; show Circ.expand genv f (c.expand1 genv) = c; rw [expand1_id genv c h]; exact ih c h

/-- **Fuel composes.**  `expand` is `expand1` iterated, so splitting the budget is free. -/
theorem expand_add (genv : GadgetEnv) : ∀ (m n : Nat) (c : Circ),
    Circ.expand genv (m + n) c = Circ.expand genv n (Circ.expand genv m c) := by
  intro m
  induction m with
  | zero => intro n c; rw [Nat.zero_add]; rfl
  | succ m ih =>
      intro n c
      have e1 : m + 1 + n = (m + n) + 1 := by omega
      rw [e1]
      show Circ.expand genv (m + n) (c.expand1 genv) = _
      rw [ih n (c.expand1 genv)]
      rfl

/-- **Fuel stability.**  Once `fuel` suffices — i.e. the result is call-free — every larger
budget produces the *literally same* program.  So `expand genv fuel c` above the threshold is a
function of `c` alone, and "the inlined program" is well defined. -/
theorem expand_stable (genv : GadgetEnv) (fuel k : Nat) (c : Circ)
    (h : (Circ.expand genv fuel c).hasCall = false) :
    Circ.expand genv (fuel + k) c = Circ.expand genv fuel c := by
  rw [expand_add genv fuel k c]; exact expand_id genv k _ h

/-- The same, phrased with `≤` — the form downstream users want. -/
theorem expand_ge (genv : GadgetEnv) {fuel f : Nat} (c : Circ) (hle : fuel ≤ f)
    (h : (Circ.expand genv fuel c).hasCall = false) :
    Circ.expand genv f c = Circ.expand genv fuel c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact expand_stable genv fuel k c h

/-- And therefore the *criterion itself* is monotone: enough fuel stays enough. -/
theorem expand_hasCall_mono (genv : GadgetEnv) {fuel f : Nat} (c : Circ) (hle : fuel ≤ f)
    (h : (Circ.expand genv fuel c).hasCall = false) :
    (Circ.expand genv f c).hasCall = false := by
  rw [expand_ge genv c hle h]; exact h

/-- `noCall` is the negation of `hasCall`, written as its own recursion, so it implies the
call-free criterion that drives §1. -/
theorem hasCall_false_of_noCall : ∀ (c : Circ), c.noCall = true → c.hasCall = false := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => intro _; rfl
  | call n args => intro h; simp [Circ.noCall] at h
  | cif c b ih => intro h; simp only [Circ.noCall] at h; simp [Circ.hasCall, ih h]
  | cifPar v n c q b ih => intro h; simp only [Circ.noCall] at h; simp [Circ.hasCall, ih h]
  | ctrl c b ih => intro h; simp only [Circ.noCall] at h; simp [Circ.hasCall, ih h]
  | embed o b ih => intro h; simp only [Circ.noCall] at h; simp [Circ.hasCall, ih h]
  | ite p a b iha ihb =>
      intro h; simp only [Circ.noCall, Bool.and_eq_true] at h
      simp [Circ.hasCall, iha h.1, ihb h.2]
  | seq a b iha ihb =>
      intro h; simp only [Circ.noCall, Bool.and_eq_true] at h
      simp [Circ.hasCall, iha h.1, ihb h.2]
  | forRange v lo hi b ih => intro h; simp only [Circ.noCall] at h; simp [Circ.hasCall, ih h]
  | forRangeH v lo hi b ih => intro h; simp only [Circ.noCall] at h; simp [Circ.hasCall, ih h]
  | forRangeDown v hi b ih => intro h; simp only [Circ.noCall] at h; simp [Circ.hasCall, ih h]

/-! ## §1b. The concrete instance — `shorGadgets` / `shorProgram`, threshold 9.

Numeric validation first (the repo's standing rule): `#guard` locates the threshold and shows it
is tight.  Only then the kernel-checked theorem, and only at the minimal fuel — every larger
fuel comes free from `expand_stable`, at zero further kernel cost. -/

-- The threshold, exhibited.  8 is not enough; 9 is.
#guard (Circ.expand shorGadgets 8 shorProgram).hasCall = true
#guard (Circ.expand shorGadgets 9 shorProgram).hasCall = false
#guard (Circ.expand shorGadgets 9 shorProgram).noCall = true
-- and it really is a fixpoint: more fuel changes nothing.
#guard Circ.expand shorGadgets 16 shorProgram = Circ.expand shorGadgets 9 shorProgram
-- and `noCall`, the predicate `rotsI?_eq_rots?` takes, holds there too.
#guard (Circ.expand shorGadgets 16 shorProgram).noCall = true

/-- Nine `expand1` passes fully inline `shorProgram` against `shorGadgets`: no `call` remains.
Checked by the kernel (`decide`). -/
theorem shorProgram_expand9_noCall :
    (Circ.expand shorGadgets 9 shorProgram).noCall = true := by decide

/-- **No call remains, for every fuel from 9 on.** One kernel evaluation (above) and `expand_stable`
give every larger fuel, including the `16` that `FormalRV/Shor/Program/AuditManifest.lean` and
`ShorFull.shorProgramExpanded` use. -/
theorem shorProgram_expand_noCall (fuel : Nat) (h : 9 ≤ fuel) :
    (Circ.expand shorGadgets fuel shorProgram).noCall = true := by
  rw [expand_ge shorGadgets shorProgram h
        (hasCall_false_of_noCall _ shorProgram_expand9_noCall)]
  exact shorProgram_expand9_noCall

/-- The object `ShorFull.shorProgramExpanded` names is therefore fully inlined — and is the
same object as at the minimal fuel. -/
theorem shorProgramExpanded_noCall :
    FormalRV.Shor.Program.shorProgramExpanded.noCall = true :=
  shorProgram_expand_noCall 16 (by omega)

theorem shorProgramExpanded_eq_min :
    FormalRV.Shor.Program.shorProgramExpanded = Circ.expand shorGadgets 9 shorProgram :=
  expand_ge shorGadgets shorProgram (by omega)
    (hasCall_false_of_noCall _ shorProgram_expand9_noCall)

/-! ## §1c. A sufficient fuel bound for an arbitrary environment — proved, not guessed.

§1b's threshold is a fact about one environment, found by evaluation.  Here is the structural
criterion behind it, for any environment.

There can be no fuel bound in general: `Circ.expand`'s own docstring records that `unaryQROM`
recurses on its address width, so `expand` never terminates on it.  What rules that out is a
**stratification** — a rank on gadget names that strictly decreases along every call inside every
gadget body.  Such an environment is acyclic by construction, and then the fuel needed is bounded
by the rank of the calls the program makes.  This is the standard well-founded-inlining argument,
and the bound below is proved by induction on the fuel, not asserted. -/

/-- The gadget names a program calls.  (Nothing in `GateLang` collects these: `badCalls` reports
only *ill-formed* calls, `hasCall` only their existence.) -/
def callNames : Circ → List String
  | .call n _ _         => [n]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callNames b
  | .ite _ a b | .seq a b => callNames a ++ callNames b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callNames b
  | _                 => []

/-- No names ⇒ no calls: `callNames` and `hasCall` see the same thing. -/
theorem hasCall_false_of_callNames_nil : ∀ (c : Circ), callNames c = [] → c.hasCall = false := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => intro _; rfl
  | call n args => intro h; simp [callNames] at h
  | cif _ b ih | ctrl _ b ih | embed _ b ih | cifPar _ _ _ _ b ih => intro h; exact ih h
  | ite p a b iha ihb =>
      intro h
      have := List.append_eq_nil_iff.mp h
      simp [Circ.hasCall, iha this.1, ihb this.2]
  | seq a b iha ihb =>
      intro h
      have := List.append_eq_nil_iff.mp h
      simp [Circ.hasCall, iha this.1, ihb this.2]
  | forRange _ _ _ b ih | forRangeH _ _ _ b ih | forRangeDown _ _ b ih => intro h; exact ih h

/-- Substitution touches arguments, never the callee's name. -/
theorem callNames_substE (σ : List (String × GExpr)) : ∀ (c : Circ),
    callNames (c.substE σ) = callNames c := by
  intro c
  induction c generalizing σ with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ => rfl
  | cif _ b ih | ctrl _ b ih | embed _ b ih => exact ih σ
  | cifPar _ _ _ _ b ih => exact ih _
  | ite p a b iha ihb =>
      show callNames (a.substE σ) ++ callNames (b.substE σ) = callNames a ++ callNames b
      rw [iha σ, ihb σ]
  | seq a b iha ihb =>
      show callNames (a.substE σ) ++ callNames (b.substE σ) = callNames a ++ callNames b
      rw [iha σ, ihb σ]
  | forRange _ _ _ b ih | forRangeH _ _ _ b ih | forRangeDown _ _ b ih => exact ih _

/-- Every gadget the program calls exists in the environment. -/
def CallsDefined (genv : GadgetEnv) (c : Circ) : Prop :=
  ∀ n ∈ callNames c, (genv.find n).isSome = true

/-- …and so does every gadget the gadgets call. -/
def GenvClosed (genv : GadgetEnv) : Prop := ∀ d ∈ genv, CallsDefined genv d.body

/-- **Stratified**: a rank on gadget names that strictly decreases along every call inside every
gadget body.  This is exactly what forbids `unaryQROM`'s self-call. -/
def Stratified (genv : GadgetEnv) (rank : String → Nat) : Prop :=
  ∀ d ∈ genv, ∀ n ∈ callNames d.body, rank n < rank d.name

/-- `GadgetEnv.find` really does return a member of the environment, with the right name. -/
theorem find_spec {genv : GadgetEnv} {n : String} {d : GadgetDef} (h : genv.find n = some d) :
    d ∈ genv ∧ d.name = n := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

/-! ### §1c-0.  The two guards the descent needs, given `expand1`'s placement and direction.

`Circ.expand1`'s call arm (`GateLang.lean` `Circ.expand1`) is not just "find `n`, substitute":
  * it looks up `dropRev n` when `n` carries the reversal marker (`isRev n`), and reverses the body;
  * at a non-identity placement it returns `(Circ.place m body).getD (.call …)` — and when `place`
    refuses (e.g. a body containing a `prim`) the call comes back unchanged, so `callNames` is still
    `[n]` and the rank ceiling does not drop.
Both make the descent step false without a hypothesis (a gadget literally named `!rev!g` with no
`g`; a `shift`-placed call to a `prim` body).  So the descent takes two stated guards:
`callsIdM` (every call carries the identity placement — on the program and on every gadget body)
and "no gadget name carries the reversal marker" (`!` is not a surface identifier character, so
every parsed library satisfies it).  Every real use discharges both by `decide`. -/

/-- Every call carries the identity placement `MapExpr.idM` (syntactically, `MapExpr.isId`). -/
def callsIdM : Circ → Bool
  | .call _ _ m         => m.isId
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callsIdM b
  | .ite _ a b | .seq a b => callsIdM a && callsIdM b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callsIdM b
  | _                 => true

/-- Substituting parameters keeps an identity placement the identity (`#i` is a binder of the map,
so `MapExpr.subst` filters it out of `σ`). -/
theorem isId_subst (σ : List (String × GExpr)) (m : MapExpr) (hm : m.isId = true) :
    (m.subst σ).isId = true := by
  cases m with
  | table es => simp [MapExpr.isId] at hm
  | gen e =>
      cases e
      case var s =>
        have hs : s = idxVar := by simpa [MapExpr.isId] using hm
        subst hs
        have hnone : (σ.filter (fun p => p.1 != idxVar)).find? (fun p => p.1 == idxVar) = none := by
          rw [List.find?_eq_none]
          intro x hx
          have := (List.mem_filter.mp hx).2
          simpa using this
        simp only [MapExpr.subst, FormalRV.Core.Symbolic.NExpr.subst, hnone]
        simp [MapExpr.isId]
      all_goals simp [MapExpr.isId] at hm

theorem callsIdM_substE : ∀ (c : Circ) (σ : List (String × GExpr)),
    callsIdM c = true → callsIdM (c.substE σ) = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => intro _ _; rfl
  | call n args m => intro σ h; exact isId_subst σ m h
  | cif _ b ih | ctrl _ b ih | embed _ b ih => intro σ h; exact ih σ h
  | cifPar _ _ _ _ b ih => intro σ h; exact ih _ h
  | ite _ a b iha ihb | seq a b iha ihb =>
      intro σ h
      simp only [callsIdM, Bool.and_eq_true] at h
      show (callsIdM (a.substE σ) && callsIdM (b.substE σ)) = true
      rw [iha σ h.1, ihb σ h.2]; rfl
  | forRange _ _ _ b ih | forRangeH _ _ _ b ih | forRangeDown _ _ b ih => intro σ h; exact ih _ h

theorem callsIdM_reverse : ∀ (c : Circ), callsIdM c = true → callsIdM c.reverse = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => intro _; rfl
  | call n args m => intro h; exact h
  | cif _ b ih | ctrl _ b ih | embed _ b ih | cifPar _ _ _ _ b ih => intro h; exact ih h
  | ite _ a b iha ihb =>
      intro h
      simp only [callsIdM, Bool.and_eq_true] at h
      show (callsIdM a.reverse && callsIdM b.reverse) = true
      rw [iha h.1, ihb h.2]; rfl
  | seq a b iha ihb =>
      intro h
      simp only [callsIdM, Bool.and_eq_true] at h
      show (callsIdM b.reverse && callsIdM a.reverse) = true
      rw [iha h.1, ihb h.2]; rfl
  | forRange _ _ _ b ih | forRangeH _ _ _ b ih =>
      intro h; exact callsIdM_substE _ _ (ih h)
  | forRangeDown _ _ b ih => intro h; exact ih h

/-- One `expand1` pass keeps every placement the identity, provided the gadget bodies do. -/
theorem callsIdM_expand1 {genv : GadgetEnv} (hid : ∀ d ∈ genv, callsIdM d.body = true) :
    ∀ (c : Circ), callsIdM c = true → callsIdM (c.expand1 genv) = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => intro _; rfl
  | call n args m =>
      intro h
      have hm : m.isId = true := h
      cases hfd : genv.find (if isRev n then dropRev n else n) with
      | none => simp only [Circ.expand1, hfd]; exact h
      | some d =>
          have hb0 : callsIdM (d.body.substE (d.params.zip args)) = true :=
            callsIdM_substE _ _ (hid d (find_spec hfd).1)
          simp only [Circ.expand1, hfd, hm, ↓reduceIte]
          split
          · exact callsIdM_reverse _ hb0
          · exact hb0
  | cif _ b ih | ctrl _ b ih | embed _ b ih | cifPar _ _ _ _ b ih => intro h; exact ih h
  | ite _ a b iha ihb | seq a b iha ihb =>
      intro h
      simp only [callsIdM, Bool.and_eq_true] at h
      show (callsIdM (a.expand1 genv) && callsIdM (b.expand1 genv)) = true
      rw [iha h.1, ihb h.2]; rfl
  | forRange _ _ _ b ih | forRangeH _ _ _ b ih | forRangeDown _ _ b ih => intro h; exact ih h

/-- **The descent step.**  One `expand1` pass strictly lowers the rank ceiling of the calls that
remain — and preserves definedness, so the argument can be iterated.

The hypotheses `callsIdM c` (identity placements) and `hnr` (no reversed gadget names) are needed
because `Circ.expand1` handles placement and direction, and the step is false without them
(§1c-0).  The gadget-body guard `hid` is needed only to iterate the step, so it appears in
`expand_hasCall_false_of_rank`, not here. -/
theorem expand1_rank {genv : GadgetEnv} {rank : String → Nat}
    (hs : Stratified genv rank) (hcl : GenvClosed genv)
    (hnr : ∀ d ∈ genv, isRev d.name = false) :
    ∀ (c : Circ) (m : Nat), CallsDefined genv c → callsIdM c = true →
      (∀ n ∈ callNames c, rank n < m + 1) →
      CallsDefined genv (c.expand1 genv) ∧ (∀ p ∈ callNames (c.expand1 genv), rank p < m) := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ =>
      intro m _ _ _
      exact ⟨fun n hn => absurd hn List.not_mem_nil, fun p hp => absurd hp List.not_mem_nil⟩
  | call n args pm =>
      intro m hd hc hr
      have hn : n ∈ callNames (Circ.call n args pm) := by simp [callNames]
      obtain ⟨d, hfd⟩ := Option.isSome_iff_exists.mp (hd n hn)
      obtain ⟨hmem, hname⟩ := find_spec hfd
      have hrev : isRev n = false := by rw [← hname]; exact hnr d hmem
      have hpm : pm.isId = true := hc
      have hE : (Circ.call n args pm).expand1 genv = d.body.substE (d.params.zip args) := by
        simp only [Circ.expand1, hrev, Bool.false_eq_true, ↓reduceIte, hfd, hpm]
      have hCN : callNames ((Circ.call n args pm).expand1 genv) = callNames d.body := by
        rw [hE, callNames_substE]
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · rw [hCN] at hp; exact hcl d hmem p hp
      · rw [hCN] at hp
        have h1 : rank p < rank d.name := hs d hmem p hp
        rw [hname] at h1
        have h2 : rank n < m + 1 := hr n hn
        omega
  | cif e b ih | ctrl e b ih | embed e b ih | cifPar _ _ e _ b ih =>
      intro m hd hc hr; exact ih m hd hc hr
  | ite p a b iha ihb =>
      intro m hd hc hr
      simp only [callsIdM, Bool.and_eq_true] at hc
      have hda : CallsDefined genv a := fun n hn => hd n (by simp [callNames, hn])
      have hdb : CallsDefined genv b := fun n hn => hd n (by simp [callNames, hn])
      have hra : ∀ n ∈ callNames a, rank n < m + 1 := fun n hn => hr n (by simp [callNames, hn])
      have hrb : ∀ n ∈ callNames b, rank n < m + 1 := fun n hn => hr n (by simp [callNames, hn])
      obtain ⟨da, ra⟩ := iha m hda hc.1 hra
      obtain ⟨db, rb⟩ := ihb m hdb hc.2 hrb
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_append.mp hq with h | h
        · exact da q h
        · exact db q h
      · rcases List.mem_append.mp hq with h | h
        · exact ra q h
        · exact rb q h
  | seq a b iha ihb =>
      intro m hd hc hr
      simp only [callsIdM, Bool.and_eq_true] at hc
      have hda : CallsDefined genv a := fun n hn => hd n (by simp [callNames, hn])
      have hdb : CallsDefined genv b := fun n hn => hd n (by simp [callNames, hn])
      have hra : ∀ n ∈ callNames a, rank n < m + 1 := fun n hn => hr n (by simp [callNames, hn])
      have hrb : ∀ n ∈ callNames b, rank n < m + 1 := fun n hn => hr n (by simp [callNames, hn])
      obtain ⟨da, ra⟩ := iha m hda hc.1 hra
      obtain ⟨db, rb⟩ := ihb m hdb hc.2 hrb
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_append.mp hq with h | h
        · exact da q h
        · exact db q h
      · rcases List.mem_append.mp hq with h | h
        · exact ra q h
        · exact rb q h
  | forRange _ _ _ b ih | forRangeH _ _ _ b ih | forRangeDown _ _ b ih =>
      intro m hd hc hr; exact ih m hd hc hr

/-- **The fuel bound.**  In a stratified, closed environment, fuel `m` inlines every call whose
rank is below `m`.  In particular: `m = 1 + max rank` always suffices, and the bound is a
statement about the ENVIRONMENT's shape, not about any particular program's size.

It carries the same two guards as `expand1_rank` (§1c-0). -/
theorem expand_hasCall_false_of_rank {genv : GadgetEnv} {rank : String → Nat}
    (hs : Stratified genv rank) (hcl : GenvClosed genv)
    (hid : ∀ d ∈ genv, callsIdM d.body = true) (hnr : ∀ d ∈ genv, isRev d.name = false) :
    ∀ (m : Nat) (c : Circ), CallsDefined genv c → callsIdM c = true →
      (∀ n ∈ callNames c, rank n < m) →
      (Circ.expand genv m c).hasCall = false := by
  intro m
  induction m with
  | zero =>
      intro c _ _ hr
      have : callNames c = [] := by
        cases hcn : callNames c with
        | nil => rfl
        | cons n t => exact absurd (hr n (by rw [hcn]; simp)) (by omega)
      exact hasCall_false_of_callNames_nil c this
  | succ m ih =>
      intro c hd hc hr
      obtain ⟨hd', hr'⟩ := expand1_rank hs hcl hnr c m hd hc hr
      show (Circ.expand genv m (c.expand1 genv)).hasCall = false
      exact ih (c.expand1 genv) hd' (callsIdM_expand1 hid c hc) hr'

/-! ### §1c-ter. `shorGadgets` is stratified

The library is written in dependency order, so the position of a gadget in the list is a
stratification. This gives a fuel bound for the environment that does not refer to `shorProgram`. It
is larger than the threshold 9 of §1b. -/

/-- The rank a gadget's position in the library gives it. -/
def libRank (genv : GadgetEnv) (n : String) : Nat := (genv.findIdx? (fun d => d.name == n)).getD 0

-- numeric validation first
#guard shorGadgets.all (fun d => (callNames d.body).all
        (fun n => libRank shorGadgets n < libRank shorGadgets d.name))
#guard shorGadgets.length = 22
#guard (callNames shorProgram).map (libRank shorGadgets) = [21]   -- the program's own call rank

theorem shorGadgets_stratified : Stratified shorGadgets (libRank shorGadgets) := by
  show ∀ d ∈ shorGadgets, ∀ n ∈ callNames d.body,
    libRank shorGadgets n < libRank shorGadgets d.name
  decide

theorem shorGadgets_closed : GenvClosed shorGadgets := by
  show ∀ d ∈ shorGadgets, ∀ n ∈ callNames d.body, (shorGadgets.find n).isSome = true
  decide

theorem shorProgram_callsDefined : CallsDefined shorGadgets shorProgram := by
  show ∀ n ∈ callNames shorProgram, (shorGadgets.find n).isSome = true
  decide

-- numeric validation of §1c-0's two guards on the real library, before the kernel checks them
#guard shorGadgets.all (fun d => callsIdM d.body)
#guard shorGadgets.all (fun d => !isRev d.name)
#guard callsIdM shorProgram

theorem shorGadgets_callsIdM : ∀ d ∈ shorGadgets, callsIdM d.body = true := by decide

theorem shorGadgets_notRev : ∀ d ∈ shorGadgets, isRev d.name = false := by decide

theorem shorProgram_callsIdM : callsIdM shorProgram = true := by decide

/-- The environment-level bound, from §1c alone. It is not tight: `modMulMCP` has library rank `21`,
so the structural argument asks for fuel `22`, while §1b shows that `9` is enough. -/
theorem shorProgram_expand22 : (Circ.expand shorGadgets 22 shorProgram).hasCall = false :=
  expand_hasCall_false_of_rank shorGadgets_stratified shorGadgets_closed shorGadgets_callsIdM
    shorGadgets_notRev 22 shorProgram shorProgram_callsDefined shorProgram_callsIdM
    (by show ∀ n ∈ callNames shorProgram, libRank shorGadgets n < 22
        decide)

/-! ### §1c-bis.  Why this is a sufficient criterion only.

The converse is false and must not be claimed: an environment can be non-stratified (even
self-recursive) and still terminate on a particular program, because `ite` guards can cut the
recursion — which is exactly what `Circ.pevalAt` exploits and `Circ.expand` does not.  §1b's
decidable criterion remains the complete answer; §1c is the structural sufficient condition. -/

end FormalRV.Descent.CallInv
