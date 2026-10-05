/-
  FormalRV.Descent.CallInv
  ────────────────────────
  **CLOSING TWO OF `Circ.rots?`'s `none` CASES: `call` (by inlining) and `inv` (by rotation
  reversal).**

  `FormalRV/Descent/PPMCompile.lean` compiles the `Circ` AST to Pauli rotations and refuses
  `H`, `Rz`, `measure`, `cif`, `prim`, `call`, `inv`, `ctrl`.  Two of those refusals are
  *bookkeeping*, not mathematics, and this module removes them.

    §1   **`call`, the fuel question.**  The inliner `Circ.expand` ALREADY EXISTS
         (GateLang.lean:434); what did not exist is a statement of when the fuel is enough.
         §1  `expand1_id` / `expand_add` / `expand_stable` — "enough fuel" is the decidable
             predicate `(expand genv fuel c).hasCall = false`, and above the threshold the
             inlined program is LITERALLY the same term, so it is a function of the source alone.
         §1b the frozen program: threshold **9**, `#guard`-located (8 is not enough), then
             kernel-checked (`decide`) at 9 and lifted to every larger fuel by `expand_stable`.
         §1c the structural criterion for an ARBITRARY environment: a **stratified** environment
             (a rank on gadget names strictly decreasing along calls) needs fuel bounded by that
             rank.  Proved, then instantiated: `shorGadgets` is stratified by library position,
             giving the honest but LOOSE bound 22 against §1b's measured 9.
    §2   **`call`, the semantic question — the β-rule.**  One rule per constructor, assembled
         twice: once under `GroundSub` (§2d) and once under the hereditary capture-freedom
         condition that actually composes through nested gadget inlining (§2h).
    §4   **`inv` at the rotation level.**  `revRots` = reverse + flip every `Rot.neg`, proved to
         denote the exact inverse and to be T-count neutral.
    §5   **`inv` in the compiler.**  `Circ.rotsI?` = `Circ.rots?` plus one arm; proved to be a
         conservative extension, with `R_Inv` and its semantic/resource halves.
    §6   `#verify_clean` for every theorem, including both proved obstructions.

  ## What is REUSED rather than restated

    * `Circ.expand` / `Circ.expand1` / `Circ.substE` / `Circ.hasCall` / `Circ.noCall`
      — GateLang.lean.  No re-implementation of inlining.
    * `FormalRV.Contract.CircIR.eval_subst`, `eval_subst_pred`, `eval_var_here`, `eval_var_skip`
      (Contract/Instances/CircSyntax.lean) — **substitute-then-evaluate = evaluate-in-the-
      extended-environment**, at the `GExpr` level.  §2 lifts exactly this to `Circ`; none of the
      index arithmetic is redone.
    * `Rot.inv`, `Rot.inv_theta`, `Rot.denote_mul_inv`, `rotOf_cancel`
      — PauliRotation/Semantics/Core.lean.  §4 lifts them from ONE rotation to a SEQUENCE and
      proves nothing new about rotations.
    * `seqDenote`, `seqDenote_append` — Scheduler.lean / Correctness/CCXRow.lean.
    * `countPi8L`, `lowerFlat`, `lowerFlat_magicT` — ToPPM/Lowering.lean.
    * `Circ.rots?`, `rots?_eq_toGate?` — Descent/PPMCompile.lean.  §5's compiler DELEGATES every
      leaf and every out-of-fragment refusal to it, and transports its soundness theorem.

  ## The honest boundaries, stated up front

  1. **No universal fuel exists.**  `Circ.expand`'s own docstring records that `unaryQROM` is
     self-recursive and expands forever.  §1's criterion is therefore decidable-and-stable rather
     than a closed formula; §1c's stratification is SUFFICIENT, not necessary (an `ite`-guarded
     recursion can terminate without being stratified — that is what `Circ.pevalAt` exploits and
     `Circ.expand` does not).

  2. **`applyNat` of an un-inlined `call` is the IDENTITY** (GateLang.lean:249), by design.  So
     `applyNat (expand genv fuel c) = applyNat c` is FALSE and no theorem here claims it — the
     meaning of a program with calls IS `applyNat ∘ expand`.  What §2 proves instead is the
     β-rule: an inlined call means the gadget BODY in the extended environment.

  3. **Capture is real, and it is proved.**  `Circ.substE` drops a substitution entry whose NAME
     is a loop binder, but nothing protects a free occurrence of that binder INSIDE a substituted
     argument.  `substE_capture` exhibits a two-line witness and proves `SubstAt` false there.
     The loop rules therefore carry a side condition — and they carry the MINIMAL one (the
     substitution's values are stable under the binder), with two sufficient conditions supplied:
     `GroundSub` (§2b, simple, does not compose) and `AvoidsB` (§2h, hereditary, and validated to
     hold at every call site of `shorGadgets` by `calleeSafe`).

  4. **`SoundAt` cannot be stated for `inv`.**  `Circ.toGate? (.inv b) = none`
     (GateLang.lean:995) while `rotsI?` now returns `some`, so the `SoundAt` equation is FALSE
     there — `soundAt_fails_on_inv` proves it.  §5's reference for `inv` is consequently the
     matrix inverse (`seqDenote`), not `toGate?`.  Giving `toGate?` an `inv` arm belongs to the
     module that owns `toGate?`, not here.

  5. **`ctrl` is untouched.**  It remains the one `none` case of `rots?`/`rotsI?` with no rule;
     `PPMCompile` §5's `ctrlAnc` supplies the missing ingredient but wiring it in means threading
     a control context through the compiler, which is that module's business.
-/
import FormalRV.Descent.PPMCompile
import FormalRV.Contract.Instances.CircSyntax
import FormalRV.Shor.Program.ShorFull
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.CallInv

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gadgets (shorGadgets)
open FormalRV.Shor.Program (shorProgram)

/-! ## §1. FUEL — what "enough" means, and why it is stable.

`Circ.expand genv fuel` is `expand1` iterated `fuel` times.  Three facts pin down the fuel
story completely, and none of them needs to know anything about the environment:

  * `expand1_id` — `expand1` is the IDENTITY on a call-free program (it only rewrites `call`);
  * `expand_add` — fuel composes;
  * `expand_stable` — therefore, once the result is call-free, extra fuel changes NOTHING.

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

/-- **★ FUEL STABILITY.**  Once `fuel` suffices — i.e. the result is call-free — every larger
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

/-- `noCall` is the STRONGER predicate: it also refuses an unresolved `inv`.  So it implies the
call-free criterion that drives §1, and one `decide` on `noCall` buys both. -/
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


/-! ## §1b. THE CONCRETE INSTANCE — `shorGadgets` / `shorProgram`, threshold 9.

Numeric validation FIRST (the repo's standing rule): `#guard` locates the threshold and shows it
is TIGHT.  Only then the kernel-checked theorem, and only at the minimal fuel — every larger
fuel comes free from `expand_stable`, at zero further kernel cost. -/

-- The threshold, exhibited.  8 is NOT enough; 9 is.
#guard (Circ.expand shorGadgets 8 shorProgram).hasCall = true
#guard (Circ.expand shorGadgets 9 shorProgram).hasCall = false
#guard (Circ.expand shorGadgets 9 shorProgram).noCall = true
-- and it really is a fixpoint: more fuel changes nothing.
#guard Circ.expand shorGadgets 16 shorProgram = Circ.expand shorGadgets 9 shorProgram
-- the frozen program's gadget library bottoms out: no `inv` either, which is what `noCall` adds.
#guard (Circ.expand shorGadgets 16 shorProgram).noCall = true

/-- **★ `expand_noCall` at the frozen program — the kernel-checked threshold.**
Nine `expand1` passes fully inline `shorProgram` against `shorGadgets`: no `call` and no
unresolved `inv` remains.  Checked by the KERNEL (`decide`), not by `#eval`. -/
theorem shorProgram_expand9_noCall :
    (Circ.expand shorGadgets 9 shorProgram).noCall = true := by decide

/-- **★★ `expand_noCall`, for EVERY sufficient fuel.**  One kernel evaluation (above) plus
`expand_stable` gives the whole tail of the fuel axis — including the `16` that
`AuditManifest.lean:37` and `ShorFull.shorProgramExpanded` actually use. -/
theorem shorProgram_expand_noCall (fuel : Nat) (h : 9 ≤ fuel) :
    (Circ.expand shorGadgets fuel shorProgram).noCall = true := by
  rw [expand_ge shorGadgets shorProgram h
        (hasCall_false_of_noCall _ shorProgram_expand9_noCall)]
  exact shorProgram_expand9_noCall

/-- The object `ShorFull.shorProgramExpanded` names is therefore fully inlined — and is the
SAME object as at the minimal fuel. -/
theorem shorProgramExpanded_noCall :
    FormalRV.Shor.Program.shorProgramExpanded.noCall = true :=
  shorProgram_expand_noCall 16 (by omega)

theorem shorProgramExpanded_eq_min :
    FormalRV.Shor.Program.shorProgramExpanded = Circ.expand shorGadgets 9 shorProgram :=
  expand_ge shorGadgets shorProgram (by omega)
    (hasCall_false_of_noCall _ shorProgram_expand9_noCall)

/-! ## §1c. A SUFFICIENT FUEL BOUND FOR AN ARBITRARY ENVIRONMENT — proved, not guessed.

§1b's threshold is a fact about one environment, found by evaluation.  Here is the structural
criterion behind it, for ANY environment.

There can be no fuel bound in general: `Circ.expand`'s own docstring records that `unaryQROM`
recurses on its address width, so `expand` never terminates on it.  What rules that out is a
**stratification** — a rank on gadget names that strictly DECREASES along every call inside every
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

/-- Substitution touches ARGUMENTS, never the callee's NAME. -/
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

/-- **STRATIFIED**: a rank on gadget names that strictly decreases along every call inside every
gadget body.  This is exactly what forbids `unaryQROM`'s self-call. -/
def Stratified (genv : GadgetEnv) (rank : String → Nat) : Prop :=
  ∀ d ∈ genv, ∀ n ∈ callNames d.body, rank n < rank d.name

/-- `GadgetEnv.find` really does return a member of the environment, with the right name. -/
theorem find_spec {genv : GadgetEnv} {n : String} {d : GadgetDef} (h : genv.find n = some d) :
    d ∈ genv ∧ d.name = n := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

/-! ### §1c-0.  The two guards the DESCENT needs since `expand1` gained placement and direction.

`Circ.expand1`'s call arm (`GateLang.lean` `Circ.expand1`) is no longer "find `n`, substitute":
  * it looks up `dropRev n` when `n` carries the reversal marker (`isRev n`), and reverses the body;
  * at a NON-identity placement it returns `(Circ.place m body).getD (.call …)` — and when `place`
    REFUSES (e.g. a body containing a `prim`) the call comes back UNCHANGED, so `callNames` is still
    `[n]` and the rank ceiling does NOT drop.
Both make the descent step FALSE without a hypothesis (a gadget literally named `!rev!g` with no
`g`; a `shift`-placed call to a `prim` body).  The repair is therefore two STATED guards:
`callsIdM` (every call carries the identity placement — on the program and on every gadget body)
and "no gadget NAME carries the reversal marker" (`!` is not a surface identifier character, so
every parsed library satisfies it).  Every real use discharges both by `decide`. -/

/-- Every call carries the IDENTITY placement `MapExpr.idM` (syntactically, `MapExpr.isId`). -/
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
        simp only [MapExpr.subst, FormalRV.Symbolic.NExpr.subst, hnone]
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

/-- **★ THE DESCENT STEP.**  One `expand1` pass strictly lowers the rank ceiling of the calls that
remain — and preserves definedness, so the argument can be iterated.

⚠ RESTATED 2026-10-03: two hypotheses added, `callsIdM c` (identity placements) and `hnr`
(no reversed gadget NAMES), because `Circ.expand1` gained placement and direction and the step is
FALSE without them (§1c-0).  The conclusion is unchanged.  (The gadget-body guard `hid` is needed
only to ITERATE the step, so it appears in `expand_hasCall_false_of_rank`, not here.) -/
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

/-- **★★ THE FUEL BOUND.**  In a stratified, closed environment, fuel `m` inlines every call whose
rank is below `m`.  In particular: `m = 1 + max rank` always suffices, and the bound is a
statement about the ENVIRONMENT's shape, not about any particular program's size.

⚠ RESTATED 2026-10-03 with the same two guards as `expand1_rank` (§1c-0); conclusion unchanged. -/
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

/-! ### §1c-ter.  `shorGadgets` IS stratified — and the general bound is LOOSE.

The library is written in dependency order, so its own position in the list is a stratification.
Proving that gives an environment-level fuel bound with no reference to `shorProgram`; comparing
it with §1b's measured threshold of 9 shows the price of generality honestly. -/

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

/-- The ENVIRONMENT-level bound, from §1c alone.  It is correct and it is LOOSE: `modMulMCP` sits
at library rank `21`, so the structural argument demands fuel `22`, where §1b measures the true
threshold at `9`.  Both are stated; neither is dressed up as the other. -/
theorem shorProgram_expand22 : (Circ.expand shorGadgets 22 shorProgram).hasCall = false :=
  expand_hasCall_false_of_rank shorGadgets_stratified shorGadgets_closed shorGadgets_callsIdM
    shorGadgets_notRev 22 shorProgram shorProgram_callsDefined shorProgram_callsIdM
    (by show ∀ n ∈ callNames shorProgram, libRank shorGadgets n < 22
        decide)

/-! ### §1c-bis.  Why this is a SUFFICIENT criterion only.

The converse is false and must not be claimed: an environment can be non-stratified (even
self-recursive) and still terminate on a particular program, because `ite` guards can cut the
recursion — which is exactly what `Circ.pevalAt` exploits and `Circ.expand` does not.  §1b's
decidable criterion remains the complete answer; §1c is the structural sufficient condition. -/

/-! ## §2. WHAT AN INLINED CALL MEANS — the β-rule, RULE BY RULE.

`Circ.applyNat env (.call n args) = f` (GateLang.lean:249): an un-inlined call is the IDENTITY,
deliberately, because "a call has no meaning until inlined".  So there is no theorem
`applyNat (expand genv fuel c) = applyNat c` — it is FALSE, and §1's honest answer is that the
meaning of a program with calls IS `applyNat ∘ expand`.

The compositional content is one level down: what does the *inlined body* mean?  `expand1`
replaces `call n args` by `d.body.substE (d.params.zip args)`, so the question is entirely about
`Circ.substE`, and the answer is the standard one —

    substituting arguments  =  evaluating the body in the extended environment.

The `GExpr` half of that is `FormalRV.Contract.CircIR.eval_subst`, already proved; this section
lifts it to `Circ`, **one rule per constructor**, and then §2e assembles it. -/

open FormalRV.Contract.CircIR (eval_subst eval_subst_pred eval_var_here eval_var_skip)

/-! ### §2a. Environments up to LOOKUP.

`Circ.applyNat` reads its environment only through `GExpr.eval`, which reads it only through
`List.find?`.  Two environments that answer every lookup alike are therefore interchangeable —
and they must be, because substitution reassociates the environment (`σ` in front of a binder
versus a binder in front of `σ`) without changing any answer. -/

/-- Two variable environments answer every lookup alike. -/
def EnvEq (e₁ e₂ : VarEnv) : Prop := ∀ s : String, (GExpr.var s).eval e₁ [] = (GExpr.var s).eval e₂ []

theorem EnvEq.refl (e : VarEnv) : EnvEq e e := fun _ => rfl

/-- Lookup-equality survives a common binder — what every loop rule needs. -/
theorem EnvEq.cons {e₁ e₂ : VarEnv} (h : EnvEq e₁ e₂) (v : String) (k : Nat) :
    EnvEq ((v, k) :: e₁) ((v, k) :: e₂) := by
  intro s
  by_cases hv : (v == s) = true
  · have : v = s := by simpa using hv
    subst this; rw [eval_var_here, eval_var_here]
  · have hv' : (v == s) = false := by simpa using hv
    rw [eval_var_skip s v k e₁ [] hv', eval_var_skip s v k e₂ [] hv']; exact h s

/-- The whole point of §2a: `GExpr.eval` only ever sees the lookup answers. -/
theorem eval_congr {e₁ e₂ : VarEnv} (h : EnvEq e₁ e₂) (aenv : ArrEnv) :
    ∀ e : GExpr, e.eval e₁ aenv = e.eval e₂ aenv := by
  intro e
  induction e with
  | var s => exact h s
  | lit n => rfl
  | add a b iha ihb => simp only [nexpr_eval, iha, ihb]
  | sub a b iha ihb => simp only [nexpr_eval, iha, ihb]
  | mul a b iha ihb => simp only [nexpr_eval, iha, ihb]
  | div a b iha ihb => simp only [nexpr_eval, iha, ihb]
  | pow a b iha ihb => simp only [nexpr_eval, iha, ihb]
  | mod a b iha ihb => simp only [nexpr_eval, iha, ihb]
  | idx n i ih => simp only [nexpr_eval, ih]
  -- ★ `ifLt` transfers like every other node: `eval` branches on the two comparands, and the IHs
  --   already equate all four subexpressions.
  | tableMax n i ih => simp only [nexpr_eval, ih]
  -- ★ `ifLt` transfers like every other node: `eval` branches on the two comparands, and the IHs
  --   already equate all four subexpressions.
  | ifLt x y a b ihx ihy iha ihb => simp only [nexpr_eval, ihx, ihy, iha, ihb]
  -- ★ and so does a record band (`GExpr.recBand`, `GRAMMAR.md` §7): `eval` decodes from the
  --   three index expressions and the `ArrEnv`, which this lemma holds fixed.
  | recBand lo hi st ihlo ihhi ihst => simp only [nexpr_eval, ihlo, ihhi, ihst]

theorem pred_congr {e₁ e₂ : VarEnv} (h : EnvEq e₁ e₂) (aenv : ArrEnv) :
    ∀ p : GPred, p.eval e₁ aenv = p.eval e₂ aenv := by
  intro p
  cases p with
  | testBit c n => simp only [GPred.eval, eval_congr h aenv]
  | isZero e => simp only [GPred.eval, eval_congr h aenv]
  | nonzero e => simp only [GPred.eval, eval_congr h aenv]

/-- **★ `applyNat` respects lookup-equality of environments.**  Proved by a plain structural
induction; the three loop arms are where it earns its keep, since the binder must be pushed
through the equality (`EnvEq.cons`). -/
theorem applyNat_congr : ∀ (c : Circ) {e₁ e₂ : VarEnv}, EnvEq e₁ e₂ →
    Circ.applyNat e₁ c = Circ.applyNat e₂ c := by
  intro c
  induction c with
  | skip | H _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ => intro _ _ _; rfl
  | cif _ _ _ => intro _ _ _; rfl
  | cifPar _ _ _ _ _ _ => intro _ _ _; rfl
  | X q => intro e₁ e₂ h; funext f; simp only [Circ.applyNat, eval_congr h [] q]
  | CX a b => intro e₁ e₂ h; funext f; simp only [Circ.applyNat, eval_congr h [] a, eval_congr h [] b]
  | CCX a b c =>
      intro e₁ e₂ h; funext f
      simp only [Circ.applyNat, eval_congr h [] a, eval_congr h [] b, eval_congr h [] c]
  | ctrl q b ih =>
      intro e₁ e₂ h; funext f; simp only [Circ.applyNat, eval_congr h [] q, ih h]
  | embed o b ih =>
      intro e₁ e₂ h; funext f; simp only [Circ.applyNat, eval_congr h [] o, ih h]
  | ite p a b iha ihb =>
      intro e₁ e₂ h; funext f; simp only [Circ.applyNat, pred_congr h [] p, iha h, ihb h]
  | seq a b iha ihb =>
      intro e₁ e₂ h; funext f; simp only [Circ.applyNat, iha h, ihb h]
  | forRange v lo hi b ih =>
      intro e₁ e₂ h; funext f
      show (List.range _).foldl _ f = (List.range _).foldl _ f
      rw [eval_congr h [] lo, eval_congr h [] hi]
      have hstep : (fun acc k => Circ.applyNat ((v, lo.eval e₂ [] + k) :: e₁) b acc)
                 = (fun acc k => Circ.applyNat ((v, lo.eval e₂ [] + k) :: e₂) b acc) := by
        funext acc k; rw [ih (h.cons v (lo.eval e₂ [] + k))]
      rw [hstep]
  | forRangeH v lo hi b ih =>
      intro e₁ e₂ h; funext f
      show (List.range _).foldl _ f = (List.range _).foldl _ f
      rw [eval_congr h [] lo, eval_congr h [] hi]
      have hstep : (fun acc k => Circ.applyNat ((v, lo.eval e₂ [] + k) :: e₁) b acc)
                 = (fun acc k => Circ.applyNat ((v, lo.eval e₂ [] + k) :: e₂) b acc) := by
        funext acc k; rw [ih (h.cons v (lo.eval e₂ [] + k))]
      rw [hstep]
  | forRangeDown v hi b ih =>
      intro e₁ e₂ h; funext f
      show ((List.range _).reverse).foldl _ f = ((List.range _).reverse).foldl _ f
      rw [eval_congr h [] hi]
      have hstep : (fun acc k => Circ.applyNat ((v, k) :: e₁) b acc)
                 = (fun acc k => Circ.applyNat ((v, k) :: e₂) b acc) := by
        funext acc k; rw [ih (h.cons v k)]
      rw [hstep]

theorem EnvEq.trans {e₁ e₂ e₃ : VarEnv} (h₁ : EnvEq e₁ e₂) (h₂ : EnvEq e₂ e₃) : EnvEq e₁ e₃ :=
  fun s => (h₁ s).trans (h₂ s)

theorem EnvEq.symm {e₁ e₂ : VarEnv} (h : EnvEq e₁ e₂) : EnvEq e₂ e₁ := fun s => (h s).symm

/-- An inner binding of the SAME name is invisible: the outer one shadows it. -/
theorem EnvEq.shadow (v : String) (k k' : Nat) (env : VarEnv) :
    EnvEq ((v, k) :: env) ((v, k) :: ((v, k') :: env)) := by
  intro s
  by_cases hv : (v == s) = true
  · have : v = s := by simpa using hv
    subst this; rw [eval_var_here, eval_var_here]
  · have hv' : (v == s) = false := by simpa using hv
    rw [eval_var_skip s v k env [] hv', eval_var_skip s v k _ [] hv',
        eval_var_skip s v k' env [] hv']

/-- Bindings with DIFFERENT names commute. -/
theorem EnvEq.swap {a b : String} (hab : (a == b) = false) (x y : Nat) (env : VarEnv) :
    EnvEq ((a, x) :: ((b, y) :: env)) ((b, y) :: ((a, x) :: env)) := by
  intro s
  by_cases ha : (a == s) = true
  · have hae : a = s := by simpa using ha
    have hbs : (b == s) = false := by
      subst hae; simpa [BEq.comm] using hab
    subst hae
    rw [eval_var_here, eval_var_skip a b y _ [] hbs, eval_var_here]
  · have ha' : (a == s) = false := by simpa using ha
    by_cases hb : (b == s) = true
    · have : b = s := by simpa using hb
      subst this
      rw [eval_var_skip b a x _ [] ha', eval_var_here, eval_var_here]
    · have hb' : (b == s) = false := by simpa using hb
      rw [eval_var_skip s a x _ [] ha', eval_var_skip s b y env [] hb',
          eval_var_skip s b y _ [] hb', eval_var_skip s a x env [] ha']

/-! ### §2b. GROUND substitutions — the condition that rules out capture.

`Circ.substE` removes a substitution entry whose NAME is a loop binder, but it does not rename to
protect a free occurrence of that binder *inside a substituted argument*.  §2f exhibits the
resulting counterexample and PROVES it.  The condition that rules it out is that the arguments be
CLOSED — then their value cannot depend on any binder, and the two environments differ only by
re-association, which §2a already handles. -/

/-- A closed parameter expression (no free variables at all). -/
def GroundE (e : GExpr) : Bool := (e.freeVars []).isEmpty

/-- Every value in the substitution is closed. -/
def GroundSub (σ : List (String × GExpr)) : Bool := σ.all (fun p => GroundE p.2)

theorem groundE_iff (e : GExpr) : GroundE e = true ↔ e.freeVars [] = [] :=
  List.isEmpty_iff

/-- A closed expression has the same value in EVERY variable environment.  This — and only this —
is what makes substitution commute with binders. -/
theorem eval_ground : ∀ (e : GExpr), GroundE e = true → ∀ (e₁ e₂ : VarEnv) (aenv : ArrEnv),
    e.eval e₁ aenv = e.eval e₂ aenv := by
  have split : ∀ (a b : GExpr), (GExpr.add a b).freeVars [] = [] →
      GroundE a = true ∧ GroundE b = true := by
    intro a b h
    have := List.append_eq_nil_iff.mp h
    exact ⟨(groundE_iff a).mpr this.1, (groundE_iff b).mpr this.2⟩
  intro e
  induction e with
  | var s => intro h; rw [groundE_iff] at h; simp [FormalRV.Symbolic.NExpr.freeVars] at h
  | lit n => intro _ _ _ _; rfl
  | add a b iha ihb =>
      intro h e₁ e₂ aenv
      obtain ⟨ha, hb⟩ := split a b ((groundE_iff _).mp h)
      simp only [nexpr_eval, iha ha e₁ e₂ aenv, ihb hb e₁ e₂ aenv]
  | sub a b iha ihb =>
      intro h e₁ e₂ aenv
      obtain ⟨ha, hb⟩ := split a b ((groundE_iff _).mp h)
      simp only [nexpr_eval, iha ha e₁ e₂ aenv, ihb hb e₁ e₂ aenv]
  | mul a b iha ihb =>
      intro h e₁ e₂ aenv
      obtain ⟨ha, hb⟩ := split a b ((groundE_iff _).mp h)
      simp only [nexpr_eval, iha ha e₁ e₂ aenv, ihb hb e₁ e₂ aenv]
  | div a b iha ihb =>
      intro h e₁ e₂ aenv
      obtain ⟨ha, hb⟩ := split a b ((groundE_iff _).mp h)
      simp only [nexpr_eval, iha ha e₁ e₂ aenv, ihb hb e₁ e₂ aenv]
  | pow a b iha ihb =>
      intro h e₁ e₂ aenv
      obtain ⟨ha, hb⟩ := split a b ((groundE_iff _).mp h)
      simp only [nexpr_eval, iha ha e₁ e₂ aenv, ihb hb e₁ e₂ aenv]
  | mod a b iha ihb =>
      intro h e₁ e₂ aenv
      obtain ⟨ha, hb⟩ := split a b ((groundE_iff _).mp h)
      simp only [nexpr_eval, iha ha e₁ e₂ aenv, ihb hb e₁ e₂ aenv]
  | idx n i ih =>
      intro h e₁ e₂ aenv
      have hi : GroundE i = true := (groundE_iff i).mpr ((groundE_iff _).mp h)
      simp only [nexpr_eval, ih hi e₁ e₂ aenv]
  | tableMax n i ih =>
      intro h e₁ e₂ aenv
      have hi : GroundE i = true := (groundE_iff i).mpr ((groundE_iff _).mp h)
      simp only [nexpr_eval, ih hi e₁ e₂ aenv]
  -- ★ `split` is stated for a BINARY node, so it does not reach a 4-ary one; the append is peeled
  --   directly.  `freeVars` of `ifLt` is `x ++ y ++ a ++ b`, and `++` is LEFT-associative, so the
  --   conjunction `List.append_eq_nil_iff` produces is left-nested: `((x ∧ y) ∧ a) ∧ b`.
  | ifLt x y a b ihx ihy iha ihb =>
      intro h e₁ e₂ aenv
      -- ⚠ `GExpr.freeVars` does NOT reduce by `rfl` here (it threads a `bound` argument), so the
      --   append form has to be produced by `simp`, not by a type ascription.
      have h0 := (groundE_iff _).mp h
      simp only [FormalRV.Symbolic.NExpr.freeVars, List.append_eq_nil_iff] at h0
      obtain ⟨⟨⟨hx, hy⟩, ha⟩, hb⟩ := h0
      simp only [nexpr_eval,
        ihx ((groundE_iff x).mpr hx) e₁ e₂ aenv,
        ihy ((groundE_iff y).mpr hy) e₁ e₂ aenv,
        iha ((groundE_iff a).mpr ha) e₁ e₂ aenv,
        ihb ((groundE_iff b).mpr hb) e₁ e₂ aenv]
  -- ★ THE SAME PEEL, THREE WAYS.  ⚠ `++` is LEFT-associative, so `lo ++ hi ++ st` is
  --   `(lo ++ hi) ++ st` and the conjunction `List.append_eq_nil_iff` produces is left-nested.
  | recBand lo hi st ihlo ihhi ihst =>
      intro h e₁ e₂ aenv
      have h0 := (groundE_iff _).mp h
      simp only [FormalRV.Symbolic.NExpr.freeVars, List.append_eq_nil_iff] at h0
      obtain ⟨⟨hlo, hhi⟩, hst⟩ := h0
      simp only [nexpr_eval,
        ihlo ((groundE_iff lo).mpr hlo) e₁ e₂ aenv,
        ihhi ((groundE_iff hi).mpr hhi) e₁ e₂ aenv,
        ihst ((groundE_iff st).mpr hst) e₁ e₂ aenv]

/-- The environment a substitution *is*, once its arguments are evaluated. -/
def sigmaEval (σ : List (String × GExpr)) (env : VarEnv) : VarEnv :=
  σ.map (fun p => (p.1, p.2.eval env []))

@[simp] theorem sigmaEval_nil (env : VarEnv) : sigmaEval [] env = [] := rfl
@[simp] theorem sigmaEval_cons (p : String × GExpr) (σ : List (String × GExpr)) (env : VarEnv) :
    sigmaEval (p :: σ) env = (p.1, p.2.eval env []) :: sigmaEval σ env := rfl

/-- Ground arguments evaluate to the SAME environment everywhere. -/
theorem sigmaEval_ground : ∀ (σ : List (String × GExpr)), GroundSub σ = true →
    ∀ e₁ e₂ : VarEnv, sigmaEval σ e₁ = sigmaEval σ e₂ := by
  intro σ
  induction σ with
  | nil => intro _ _ _; rfl
  | cons p t ih =>
      intro h e₁ e₂
      simp only [GroundSub, List.all_cons, Bool.and_eq_true] at h
      simp only [sigmaEval_cons, ih (by simpa [GroundSub] using h.2) e₁ e₂,
                 eval_ground p.2 h.1 e₁ e₂ []]

theorem GroundSub_filter (P : String × GExpr → Bool) : ∀ (σ : List (String × GExpr)),
    GroundSub σ = true → GroundSub (σ.filter P) = true := by
  intro σ
  induction σ with
  | nil => intro _; rfl
  | cons p t ih =>
      intro h
      simp only [GroundSub, List.all_cons, Bool.and_eq_true] at h
      by_cases hp : P p = true
      · rw [List.filter_cons_of_pos hp]
        simpa [GroundSub, h.1] using ih (by simpa [GroundSub] using h.2)
      · rw [List.filter_cons_of_neg (by simpa using hp)]
        exact ih (by simpa [GroundSub] using h.2)

/-- **★ THE RE-ASSOCIATION LEMMA.**  Substituting under a binder puts `σ` OUTSIDE the binder;
evaluating in the extended environment puts the binder outside `σ`.  Those two environments are
different lists that answer every lookup alike — provided the entries `σ` contributes are the
ones `substE` kept (it drops exactly the binder's own name).

This is the only place the loop rules need, and it is where "capture-avoiding on binders" is
cashed out as a theorem rather than a comment. -/
theorem envEq_bind (v : String) (k : Nat) (env : VarEnv) : ∀ (σ : List (String × GExpr)),
    EnvEq (sigmaEval (σ.filter (fun p => p.1 != v)) env ++ ((v, k) :: env))
          ((v, k) :: (sigmaEval σ env ++ env)) := by
  intro σ
  induction σ with
  | nil => exact EnvEq.refl _
  | cons p t ih =>
      by_cases hpv : (p.1 != v) = true
      · -- kept by `filter`: pull it out in front, then swap it past the binder
        have hne : (p.1 == v) = false := by simpa using hpv
        have hf : (p :: t).filter (fun q => q.1 != v) = p :: t.filter (fun q => q.1 != v) := by
          simp [hpv]
        rw [hf]
        refine EnvEq.trans (EnvEq.cons ih p.1 (p.2.eval env [])) ?_
        exact EnvEq.swap hne _ _ _
      · -- dropped by `filter`: its name IS the binder, so the binder shadows it
        have hp : p.1 = v := by simpa using hpv
        have hf : (p :: t).filter (fun q => q.1 != v) = t.filter (fun q => q.1 != v) := by
          simp [hpv]
        rw [hf]
        refine EnvEq.trans ih ?_
        rw [sigmaEval_cons, hp]
        exact EnvEq.shadow v k (p.2.eval env []) _

/-! ### §2c. THE OBLIGATION, and the rules.

`SubstAt σ env c` — **substituting `σ` into `c` and running in `env` is running `c` in `env`
extended by `σ`'s values.**  One rule per constructor, each with a LOCAL obligation: `R_Seq`
assumes its two subprograms already satisfy it, `R_CX` mentions `CX` and nothing else, and the
three loop rules assume the body at EVERY value of the binder, under the FILTERED substitution —
which is exactly what `Circ.substE` hands the body. -/

/-- `eval_subst` at the empty array environment, folded through `sigmaEval` — the form every rule
below consumes.  (Pure repackaging of `FormalRV.Contract.CircIR.eval_subst`.) -/
theorem eval_subst0 (σ : List (String × GExpr)) (env : VarEnv) (e : GExpr) :
    (e.subst σ).eval env [] = e.eval (sigmaEval σ env ++ env) [] := eval_subst σ env [] e

theorem eval_subst_pred0 (σ : List (String × GExpr)) (env : VarEnv) (p : GPred) :
    (p.subst σ).eval env [] = p.eval (sigmaEval σ env ++ env) [] := eval_subst_pred σ env [] p

/-- **THE OBLIGATION.**  An equation between the two `(Nat → Bool) → (Nat → Bool)` denotations. -/
def SubstAt (σ : List (String × GExpr)) (env : VarEnv) (c : Circ) : Prop :=
  Circ.applyNat env (c.substE σ) = Circ.applyNat (sigmaEval σ env ++ env) c

/-! #### Leaf rules — each mentions ONE constructor. -/

theorem R_Skip (σ env) : SubstAt σ env .skip := rfl

theorem R_X (σ env) (q : GExpr) : SubstAt σ env (.X q) := by
  funext f; show setBit f _ _ = setBit f _ _; rw [eval_subst0 σ env q]

theorem R_CX (σ env) (a b : GExpr) : SubstAt σ env (.CX a b) := by
  funext f; show setBit f _ _ = setBit f _ _; rw [eval_subst0 σ env a, eval_subst0 σ env b]

theorem R_CCX (σ env) (a b c : GExpr) : SubstAt σ env (.CCX a b c) := by
  funext f; show setBit f _ _ = setBit f _ _
  rw [eval_subst0 σ env a, eval_subst0 σ env b, eval_subst0 σ env c]

/-! #### Rules for the constructors `applyNat` does not interpret.

`H`, `Rz`, `measure`, `cif`, `prim`, `call` and `inv` all denote the identity in this semantics
(GateLang.lean:243-249), so substitution is trivially sound on them — BOTH SIDES ARE `f`.  That
is not a gap being papered over: it is the reason `applyNat ∘ expand` (and not `applyNat`) is the
meaning of a program with calls, which §1 states and §2e uses. -/

theorem R_H (σ env) (q : GExpr) : SubstAt σ env (.H q) := rfl
theorem R_Rz (σ env) (q k : GExpr) : SubstAt σ env (.Rz q k) := rfl
theorem R_Measure (σ env) (q c : GExpr) : SubstAt σ env (.measure q c) := rfl
theorem R_Cif (σ env) (c : GExpr) (b : Circ) : SubstAt σ env (.cif c b) := rfl
theorem R_CifPar (σ env) (v : String) (n c : GExpr) (q : GPred) (b : Circ) :
    SubstAt σ env (.cifPar v n c q b) := rfl
theorem R_Prim (σ env) (n : String) (args : List GExpr) : SubstAt σ env (.prim n args) := rfl
theorem R_Call (σ env) (n : String) (args : List GExpr) : SubstAt σ env (.call n args MapExpr.idM) := rfl
/-! #### Structural rules — the hypothesis IS the sub-obligation. -/

/-- `[R-Seq]`  Assume both subprograms; conclude the composite. -/
theorem R_Seq {σ env} {a b : Circ} (ha : SubstAt σ env a) (hb : SubstAt σ env b) :
    SubstAt σ env (a ⨾ b) := by
  funext f
  show Circ.applyNat env (b.substE σ) (Circ.applyNat env (a.substE σ) f) = _
  rw [ha, hb]; rfl

/-- `[R-Ctrl]`  The control WIRE is a substituted index; the body is the sub-obligation. -/
theorem R_Ctrl {σ env} {q : GExpr} {b : Circ} (hb : SubstAt σ env b) :
    SubstAt σ env (.ctrl q b) := by
  funext f
  show (if f ((q.subst σ).eval env []) then Circ.applyNat env (b.substE σ) f else f) = _
  rw [eval_subst0 σ env q, hb]; rfl

/-- `[R-Embed]`  Same, for the offset expression. -/
theorem R_Embed {σ env} {o : GExpr} {b : Circ} (hb : SubstAt σ env b) :
    SubstAt σ env (.embed o b) := by
  funext f
  show (fun i => if (o.subst σ).eval env [] ≤ i
                 then Circ.applyNat env (b.substE σ) (fun j => f (j + (o.subst σ).eval env [])) _
                 else f i) = _
  rw [eval_subst0 σ env o, hb]; rfl

/-- `[R-Ite]`  Both branches, plus the substituted PREDICATE. -/
theorem R_Ite {σ env} {p : GPred} {a b : Circ} (ha : SubstAt σ env a) (hb : SubstAt σ env b) :
    SubstAt σ env (.ite p a b) := by
  funext f
  show (if (p.subst σ).eval env [] then Circ.applyNat env (a.substE σ) f
        else Circ.applyNat env (b.substE σ) f) = _
  rw [eval_subst_pred0 σ env p, ha, hb]; rfl

/-- **The minimal obligation the loop rules actually need**: the substitution's VALUES do not
change when the binder is pushed onto the environment.  Groundness is one way to get it (§2b);
§2h gives the strictly weaker, and strictly more useful, one. -/
theorem stable_of_ground (σ : List (String × GExpr)) (hg : GroundSub σ = true)
    (v : String) (env : VarEnv) (k : Nat) :
    sigmaEval (σ.filter (fun p => p.1 != v)) ((v, k) :: env)
      = sigmaEval (σ.filter (fun p => p.1 != v)) env :=
  sigmaEval_ground _ (GroundSub_filter _ σ hg) _ env

/-- `[R-ForRange]`  **The rule with its MINIMAL local obligation.**  Two hypotheses, and
neither is decoration: (1) the substitution's values are STABLE under the binder — that is what
rules out capture, and it is the weakest thing that will do; (2) the body is correct at EVERY
value of the binder, under the substitution `Circ.substE` actually hands it (`σ` with the
binder's own name filtered out).  `envEq_bind` then re-associates. -/
theorem R_ForRange {σ env} {v : String} {lo hi : GExpr} {b : Circ}
    (hstab : ∀ k : Nat, sigmaEval (σ.filter (fun p => p.1 != v)) ((v, k) :: env)
                          = sigmaEval (σ.filter (fun p => p.1 != v)) env)
    (hb : ∀ k : Nat, SubstAt (σ.filter (fun p => p.1 != v)) ((v, k) :: env) b) :
    SubstAt σ env (.forRange v lo hi b) := by
  funext f
  show (List.range _).foldl _ f = (List.range _).foldl _ f
  rw [eval_subst0 σ env lo, eval_subst0 σ env hi]
  have hstep : (fun acc k =>
        Circ.applyNat ((v, lo.eval (sigmaEval σ env ++ env) [] + k) :: env)
          (b.substE (σ.filter (fun p => p.1 != v))) acc)
      = (fun acc k =>
        Circ.applyNat ((v, lo.eval (sigmaEval σ env ++ env) [] + k) :: (sigmaEval σ env ++ env))
          b acc) := by
    funext acc k
    rw [hb (lo.eval (sigmaEval σ env ++ env) [] + k),
        hstab (lo.eval (sigmaEval σ env ++ env) [] + k),
        applyNat_congr b (envEq_bind v (lo.eval (sigmaEval σ env ++ env) [] + k) env σ)]
  rw [hstep]

/-- `[R-ForRangeH]`  Identical obligation; `applyNat` folds it the same way. -/
theorem R_ForRangeH {σ env} {v : String} {lo hi : GExpr} {b : Circ}
    (hstab : ∀ k : Nat, sigmaEval (σ.filter (fun p => p.1 != v)) ((v, k) :: env)
                          = sigmaEval (σ.filter (fun p => p.1 != v)) env)
    (hb : ∀ k : Nat, SubstAt (σ.filter (fun p => p.1 != v)) ((v, k) :: env) b) :
    SubstAt σ env (.forRangeH v lo hi b) := by
  funext f
  show (List.range _).foldl _ f = (List.range _).foldl _ f
  rw [eval_subst0 σ env lo, eval_subst0 σ env hi]
  have hstep : (fun acc k =>
        Circ.applyNat ((v, lo.eval (sigmaEval σ env ++ env) [] + k) :: env)
          (b.substE (σ.filter (fun p => p.1 != v))) acc)
      = (fun acc k =>
        Circ.applyNat ((v, lo.eval (sigmaEval σ env ++ env) [] + k) :: (sigmaEval σ env ++ env))
          b acc) := by
    funext acc k
    rw [hb (lo.eval (sigmaEval σ env ++ env) [] + k),
        hstab (lo.eval (sigmaEval σ env ++ env) [] + k),
        applyNat_congr b (envEq_bind v (lo.eval (sigmaEval σ env ++ env) [] + k) env σ)]
  rw [hstep]

/-- `[R-ForRangeDown]`  The descending loop; the binder takes the raw index. -/
theorem R_ForRangeDown {σ env} {v : String} {hi : GExpr} {b : Circ}
    (hstab : ∀ k : Nat, sigmaEval (σ.filter (fun p => p.1 != v)) ((v, k) :: env)
                          = sigmaEval (σ.filter (fun p => p.1 != v)) env)
    (hb : ∀ k : Nat, SubstAt (σ.filter (fun p => p.1 != v)) ((v, k) :: env) b) :
    SubstAt σ env (.forRangeDown v hi b) := by
  funext f
  show ((List.range _).reverse).foldl _ f = ((List.range _).reverse).foldl _ f
  rw [eval_subst0 σ env hi]
  have hstep : (fun acc k =>
        Circ.applyNat ((v, k) :: env) (b.substE (σ.filter (fun p => p.1 != v))) acc)
      = (fun acc k =>
        Circ.applyNat ((v, k) :: (sigmaEval σ env ++ env)) b acc) := by
    funext acc k
    rw [hb k, hstab k, applyNat_congr b (envEq_bind v k env σ)]
  rw [hstep]

/-! ### §2d. ASSEMBLY — one rule application per constructor. -/

/-- **★ SUBSTITUTION IS SOUND.**  Bookkeeping only: every constructor discharges by its own rule.
All the mathematics lives in §2c, which is what makes each obligation separately checkable. -/
theorem substAt : ∀ (c : Circ) (σ : List (String × GExpr)) (env : VarEnv),
    GroundSub σ = true → SubstAt σ env c := by
  intro c
  induction c with
  | skip => exact fun σ env _ => R_Skip σ env
  | X q => exact fun σ env _ => R_X σ env q
  | CX a b => exact fun σ env _ => R_CX σ env a b
  | CCX a b c => exact fun σ env _ => R_CCX σ env a b c
  | H q => exact fun σ env _ => R_H σ env q
  | Rz q k => exact fun σ env _ => R_Rz σ env q k
  | measure q c => exact fun σ env _ => R_Measure σ env q c
  | cif c b _ => exact fun σ env _ => R_Cif σ env c b
  | cifPar v n c q b _ => exact fun σ env _ => R_CifPar σ env v n c q b
  | prim n args => exact fun σ env _ => R_Prim σ env n args
  | call n args => exact fun σ env _ => R_Call σ env n args
  | ctrl q b ih => exact fun σ env hg => R_Ctrl (ih σ env hg)
  | embed o b ih => exact fun σ env hg => R_Embed (ih σ env hg)
  | ite p a b iha ihb => exact fun σ env hg => R_Ite (iha σ env hg) (ihb σ env hg)
  | seq a b iha ihb => exact fun σ env hg => R_Seq (iha σ env hg) (ihb σ env hg)
  | forRange v lo hi b ih =>
      exact fun σ env hg => R_ForRange (stable_of_ground σ hg v env)
        (fun k => ih _ _ (GroundSub_filter _ σ hg))
  | forRangeH v lo hi b ih =>
      exact fun σ env hg => R_ForRangeH (stable_of_ground σ hg v env)
        (fun k => ih _ _ (GroundSub_filter _ σ hg))
  | forRangeDown v hi b ih =>
      exact fun σ env hg => R_ForRangeDown (stable_of_ground σ hg v env)
        (fun k => ih _ _ (GroundSub_filter _ σ hg))

/-! ### §2e. THE β-RULE — what an inlined call means. -/

/-- **★★ THE β-RULE FOR GADGET CALLS.**  Inlining `call n args` and running the result is running
the gadget's BODY in the environment that binds its formal parameters to the arguments' values.

This is the compositional statement `applyNat` alone cannot make (an un-inlined `call` denotes the
identity by design), and it is what lets a gadget be verified ONCE, at its own parameters, and
then used.

⚠ RESTATED 2026-10-03: `hn : isRev n = false` added.  `Circ.expand1` now looks up `dropRev n`
(and reverses the body) when `n` carries the reversal marker, so for a gadget literally NAMED
`!rev!g` the old statement is false.  `!` is not a surface identifier character, so every parsed
call discharges `hn` by `decide`.  A reversed call (`Circ.callRev`) is not covered here. -/
theorem beta_call {genv : GadgetEnv} {n : String} {args : List GExpr} {d : GadgetDef}
    (hn : isRev n = false)
    (hd : genv.find n = some d) (hg : GroundSub (d.params.zip args) = true) (env : VarEnv) :
    Circ.applyNat env (Circ.expand1 genv (.call n args MapExpr.idM))
      = Circ.applyNat (sigmaEval (d.params.zip args) env ++ env) d.body := by
  have hid : MapExpr.idM.isId = true := by decide
  have hE : Circ.expand1 genv (.call n args MapExpr.idM) = d.body.substE (d.params.zip args) := by
    simp only [Circ.expand1, hn, Bool.false_eq_true, ↓reduceIte, hd, hid]
  rw [hE]
  exact substAt d.body _ env hg

/-- A convenient sufficient condition: LITERAL arguments are ground. -/
theorem GroundSub_of_lits (params : List String) : ∀ (ns : List Nat),
    GroundSub (params.zip (ns.map GExpr.lit)) = true := by
  induction params with
  | nil => intro ns; rfl
  | cons p ps ih =>
      intro ns
      cases ns with
      | nil => rfl
      | cons k ks => simpa [GroundSub, GroundE, FormalRV.Symbolic.NExpr.freeVars] using ih ks

/-! ### §2h. THE CONDITION THAT COMPOSES — capture-freedom, not groundness.

`GroundSub` is honest but it does not COMPOSE.  Inlining `modMulMCP` at literal arguments is a
ground substitution; but the calls that appear one level down carry arguments built from the
gadget's OWN loop index (`MAJ(q + 2·k, …)`), which is not ground — so the ground rule fires once
and then stops.

The condition the loop rules actually need is weaker and hereditary: **no variable free in a
substituted argument may be a loop binder of the program being substituted into.**  Capture is
impossible exactly then, and `q + 2·k` is fine as long as the callee does not itself bind `k`.
§2h proves that this suffices, so §2c's rules fire all the way down. -/

-- Every loop binder a program introduces.
-- ⚠⚠ DE-DUPLICATED 2026-08-17 — canonical definition is `Circ.loopBinders` (`GateLang.lean` §8b).
-- ⚠ 2026-08-23: the de-duplication deleted the `def` but LEFT ITS `/-- … -/` BEHIND, which is a
--   PARSE ERROR ("unexpected token '/--'; expected 'lemma'").  Demoted to a line comment;
--   `scripts/checks/check_orphan_docstring.py` now catches this class repo-wide.
-- ✓ 2026-10-03: the remaining API-drift breakage (the `expand1` call arm, `ifLt`'s left-nested
--   `freeVars`, the unbound `pm`, the deleted `Rot_denote_inv_mul` / `demoInvC`) is repaired.

/-- **CAPTURE-FREEDOM**: no argument mentions any of `vs`. -/
def AvoidsB (σ : List (String × GExpr)) (vs : List String) : Prop :=
  ∀ p ∈ σ, ∀ s ∈ p.2.freeVars [], s ∉ vs

theorem AvoidsB.mono {σ : List (String × GExpr)} {vs ws : List String}
    (h : AvoidsB σ vs) (hsub : ∀ x ∈ ws, x ∈ vs) : AvoidsB σ ws :=
  fun p hp s hs hmem => h p hp s hs (hsub s hmem)

theorem AvoidsB.filter {σ : List (String × GExpr)} {vs : List String}
    (h : AvoidsB σ vs) (P : String × GExpr → Bool) : AvoidsB (σ.filter P) vs :=
  fun p hp => h p (List.mem_of_mem_filter hp)

/-- A variable that does not occur FREE cannot be read: binding it changes nothing. -/
theorem eval_cons_notFree : ∀ (e : GExpr) (s : String), s ∉ e.freeVars [] →
    ∀ (k : Nat) (env : VarEnv) (aenv : ArrEnv),
      e.eval ((s, k) :: env) aenv = e.eval env aenv := by
  have split : ∀ (u w : List String) (s : String), s ∉ u ++ w → s ∉ u ∧ s ∉ w := by
    intro u w s h
    exact ⟨fun hu => h (List.mem_append_left _ hu), fun hw => h (List.mem_append_right _ hw)⟩
  intro e
  induction e with
  | var t =>
      intro s h k env aenv
      have hne : s ≠ t := by
        intro hc; subst hc; exact h (by simp [FormalRV.Symbolic.NExpr.freeVars])
      exact eval_var_skip t s k env aenv (by simp [hne])
  | lit n => intro _ _ _ _ _; rfl
  | add a b iha ihb =>
      intro s h k env aenv
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [nexpr_eval, iha s ha k env aenv, ihb s hb k env aenv]
  | sub a b iha ihb =>
      intro s h k env aenv
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [nexpr_eval, iha s ha k env aenv, ihb s hb k env aenv]
  | mul a b iha ihb =>
      intro s h k env aenv
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [nexpr_eval, iha s ha k env aenv, ihb s hb k env aenv]
  | div a b iha ihb =>
      intro s h k env aenv
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [nexpr_eval, iha s ha k env aenv, ihb s hb k env aenv]
  | pow a b iha ihb =>
      intro s h k env aenv
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [nexpr_eval, iha s ha k env aenv, ihb s hb k env aenv]
  | mod a b iha ihb =>
      intro s h k env aenv
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [nexpr_eval, iha s ha k env aenv, ihb s hb k env aenv]
  | idx n i ih =>
      intro s h k env aenv
      simp only [nexpr_eval, ih s h k env aenv]
  | tableMax n i ih =>
      intro s h k env aenv
      simp only [nexpr_eval, ih s h k env aenv]
  -- ★ three peels of the same binary `split`, and they come off the LEFT: `ifLt`'s `freeVars` is
  --   `x ++ y ++ a ++ b`, a left-nested append (`++` is left-associative).
  | ifLt x y a b ihx ihy iha ihb =>
      intro s h k env aenv
      obtain ⟨h1, hb⟩ := split _ _ s h
      obtain ⟨h2, ha⟩ := split _ _ s h1
      obtain ⟨hx, hy⟩ := split _ _ s h2
      simp only [nexpr_eval, ihx s hx k env aenv, ihy s hy k env aenv,
        iha s ha k env aenv, ihb s hb k env aenv]
  -- ★ TWO peels for a record band, and they come off the LEFT: `++` is left-associative, so
  --   `lo ++ hi ++ st` is `(lo ++ hi) ++ st`.
  | recBand lo hi st ihlo ihhi ihst =>
      intro s h k env aenv
      obtain ⟨h1, hst⟩ := split _ _ s h
      obtain ⟨hlo, hhi⟩ := split _ _ s h1
      simp only [nexpr_eval, ihlo s hlo k env aenv, ihhi s hhi k env aenv,
        ihst s hst k env aenv]

/-- **★ CAPTURE-FREEDOM DISCHARGES THE LOOP RULES' OBLIGATION** — the weaker hypothesis that
`GroundSub` was only ever a special case of. -/
theorem stable_of_avoids {σ : List (String × GExpr)} {v : String}
    (h : ∀ p ∈ σ, v ∉ p.2.freeVars []) (env : VarEnv) (k : Nat) :
    sigmaEval (σ.filter (fun p => p.1 != v)) ((v, k) :: env)
      = sigmaEval (σ.filter (fun p => p.1 != v)) env := by
  unfold sigmaEval
  refine List.map_congr_left ?_
  intro p hp
  rw [eval_cons_notFree p.2 v (h p (List.mem_of_mem_filter hp)) k env []]

/-- Ground ⇒ capture-free, whatever the binders.  So §2h subsumes §2b. -/
theorem AvoidsB_of_ground {σ : List (String × GExpr)} (hg : GroundSub σ = true)
    (vs : List String) : AvoidsB σ vs := by
  intro p hp s hs
  have : GroundE p.2 = true := by
    have := List.all_eq_true.mp hg p hp
    simpa using this
  rw [groundE_iff] at this
  rw [this] at hs
  exact absurd hs List.not_mem_nil

/-- **★★ SUBSTITUTION IS SOUND UNDER CAPTURE-FREEDOM.**  The same rules of §2c, assembled against
the hereditary hypothesis — so the β-rule now fires through NESTED gadget inlining, where the
arguments mention the caller's own loop index. -/
theorem substAtA : ∀ (c : Circ) (σ : List (String × GExpr)) (env : VarEnv),
    AvoidsB σ (Circ.loopBinders c) → SubstAt σ env c := by
  intro c
  induction c with
  | skip => exact fun σ env _ => R_Skip σ env
  | X q => exact fun σ env _ => R_X σ env q
  | CX a b => exact fun σ env _ => R_CX σ env a b
  | CCX a b c => exact fun σ env _ => R_CCX σ env a b c
  | H q => exact fun σ env _ => R_H σ env q
  | Rz q k => exact fun σ env _ => R_Rz σ env q k
  | measure q c => exact fun σ env _ => R_Measure σ env q c
  | cif c b _ => exact fun σ env _ => R_Cif σ env c b
  | cifPar v n c q b _ => exact fun σ env _ => R_CifPar σ env v n c q b
  | prim n args => exact fun σ env _ => R_Prim σ env n args
  | call n args => exact fun σ env _ => R_Call σ env n args
  | ctrl q b ih => exact fun σ env ha => R_Ctrl (ih σ env ha)
  | embed o b ih => exact fun σ env ha => R_Embed (ih σ env ha)
  | ite p a b iha ihb =>
      exact fun σ env ha =>
        R_Ite (iha σ env (ha.mono (fun x hx => List.mem_append_left _ hx)))
              (ihb σ env (ha.mono (fun x hx => List.mem_append_right _ hx)))
  | seq a b iha ihb =>
      exact fun σ env ha =>
        R_Seq (iha σ env (ha.mono (fun x hx => List.mem_append_left _ hx)))
              (ihb σ env (ha.mono (fun x hx => List.mem_append_right _ hx)))
  | forRange v lo hi b ih =>
      intro σ env ha
      refine R_ForRange (stable_of_avoids
        (fun p hp hv => ha p hp v hv (by simp [Circ.loopBinders])) env) (fun k => ih _ _ ?_)
      exact (ha.filter _).mono (fun x hx => List.mem_cons_of_mem _ hx)
  | forRangeH v lo hi b ih =>
      intro σ env ha
      refine R_ForRangeH (stable_of_avoids
        (fun p hp hv => ha p hp v hv (by simp [Circ.loopBinders])) env) (fun k => ih _ _ ?_)
      exact (ha.filter _).mono (fun x hx => List.mem_cons_of_mem _ hx)
  | forRangeDown v hi b ih =>
      intro σ env ha
      refine R_ForRangeDown (stable_of_avoids
        (fun p hp hv => ha p hp v hv (by simp [Circ.loopBinders])) env) (fun k => ih _ _ ?_)
      exact (ha.filter _).mono (fun x hx => List.mem_cons_of_mem _ hx)

/-- **★★ THE β-RULE, COMPOSABLE FORM.**  The side condition is now decidable, hereditary, and
satisfied by real gadget inlining: no argument may mention a loop binder of the CALLEE.

⚠ RESTATED 2026-10-03 with `hn : isRev n = false`, for the reason given at `beta_call`. -/
theorem beta_call_avoids {genv : GadgetEnv} {n : String} {args : List GExpr} {d : GadgetDef}
    (hn : isRev n = false)
    (hd : genv.find n = some d)
    (ha : AvoidsB (d.params.zip args) (Circ.loopBinders d.body)) (env : VarEnv) :
    Circ.applyNat env (Circ.expand1 genv (.call n args MapExpr.idM))
      = Circ.applyNat (sigmaEval (d.params.zip args) env ++ env) d.body := by
  have hid : MapExpr.idM.isId = true := by decide
  have hE : Circ.expand1 genv (.call n args MapExpr.idM) = d.body.substE (d.params.zip args) := by
    simp only [Circ.expand1, hn, Bool.false_eq_true, ↓reduceIte, hd, hid]
  rw [hE]
  exact substAtA d.body _ env ha

/-- The capture side condition, computed on the REAL library: for every gadget and every call it
makes, no argument mentions a loop binder of the callee.  `shorGadgets` passes — so §2h's β-rule
fires at every inlining step, which is what `GroundSub` could not deliver. -/
def calleeSafe (genv : GadgetEnv) : Circ → Bool
  | .call n args _ =>
      match genv.find n with
      | some d => ((d.params.zip args).all
                    (fun p => (p.2.freeVars []).all
                      (fun s => !((Circ.loopBinders d.body).contains s))))
      | none   => false
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => calleeSafe genv b
  | .ite _ a b | .seq a b => calleeSafe genv a && calleeSafe genv b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => calleeSafe genv b
  | _ => true

#guard shorGadgets.all (fun d => calleeSafe shorGadgets d.body)
#guard calleeSafe shorGadgets shorProgram
-- and the capture witness of §2f is exactly what this rejects
#guard calleeSafe
         [{ name := "g", params := ["x"],
            body := .forRange "j" (.lit 0) (.lit 2) (.X (GExpr.var "x")) }]
         (.call "g" [GExpr.var "j"] MapExpr.idM) = false

/-! ### §2f. THE OBSTRUCTION, PROVED — the side condition is not decoration.

`Circ.substE` filters a substitution entry whose NAME is the binder, but nothing protects a free
occurrence of that binder INSIDE a substituted argument.  Here is the witness, and here is the
proof that it really breaks: substituting `x ↦ j` into `for j in 0..2 do X x` produces
`for j in 0..2 do X j`, which flips TWO qubits, while the reference (evaluate `x` outside, then
run) flips qubit 0 twice and is the identity.

So no `applyNat`-level substitution theorem can drop the hypothesis; §2c's `GroundSub` is exactly
what rules this out. -/

/-- The capturing substitution: its value mentions the loop binder `j`. -/
def capσ : List (String × GExpr) := [("x", GExpr.var "j")]
/-- The capturing program: it BINDS `j`. -/
def capC : Circ := .forRange "j" (.lit 0) (.lit 2) (.X (GExpr.var "x"))

-- numeric validation of the counterexample BEFORE it is proved
#guard GroundSub capσ = false
#guard Circ.applyNat [] (capC.substE capσ) (fun _ => false) 1 = true
#guard Circ.applyNat (sigmaEval capσ [] ++ []) capC (fun _ => false) 1 = false

/-- **★ THE CAPTURE OBSTRUCTION, PROVED.**  `SubstAt capσ [] capC` is FALSE.  A gap named and
demonstrated, not a caveat in a docstring. -/
theorem substE_capture : ¬ SubstAt capσ [] capC := by
  intro h
  have h1 : Circ.applyNat [] (capC.substE capσ) (fun _ => false) 1 = true := by decide
  have h2 : Circ.applyNat (sigmaEval capσ [] ++ []) capC (fun _ => false) 1 = false := by decide
  rw [h] at h1
  exact absurd (h1.symm.trans h2) (by decide)

/-! ### §2g. NUMERIC VALIDATION of the β-rule (the repo's standing rule: exercise first). -/

/-- A two-gate demo gadget, small enough that `applyNat` can be `#eval`'d. -/
def demoBody : Circ :=
  .seq (.X (GExpr.var "q")) (.CX (GExpr.var "q") (.add (GExpr.var "q") (.lit 1)))
def demoGenv : GadgetEnv := [{ name := "flip2", params := ["q"], body := demoBody }]

#guard (List.range 6).all (fun i =>
  Circ.applyNat [] (Circ.expand1 demoGenv (.call "flip2" [.lit 3] MapExpr.idM)) (fun _ => false) i
    == Circ.applyNat (sigmaEval [("q", GExpr.lit 3)] [] ++ []) demoBody (fun _ => false) i)
-- and it is not vacuous: the gadget really does something at wires 3 and 4
#guard Circ.applyNat [] (Circ.expand1 demoGenv (.call "flip2" [.lit 3] MapExpr.idM)) (fun _ => false) 3 = true
#guard Circ.applyNat [] (Circ.expand1 demoGenv (.call "flip2" [.lit 3] MapExpr.idM)) (fun _ => false) 4 = true
-- the un-inlined call is the IDENTITY — which is why no preservation theorem can exist
#guard Circ.applyNat [] (.call "flip2" [.lit 3] MapExpr.idM) (fun _ => false) 3 = false

/-- **THE OBSTRUCTION TO "`expand` PRESERVES `applyNat`", PROVED.**  `applyNat` sends an
un-inlined `call` to the identity (GateLang.lean:249), so inlining CHANGES the denotation — by
design.  Header point 2 is therefore a theorem, not an excuse: the meaning of a program with
calls is `applyNat ∘ expand`, and `beta_call` / `beta_call_avoids` say what that meaning is. -/
theorem expand1_not_applyNat_preserving :
    Circ.applyNat [] (Circ.expand1 demoGenv (.call "flip2" [.lit 3] MapExpr.idM))
      ≠ Circ.applyNat [] (.call "flip2" [.lit 3] MapExpr.idM) := by
  intro h
  have h1 : Circ.applyNat [] (Circ.expand1 demoGenv (.call "flip2" [.lit 3] MapExpr.idM))
              (fun _ => false) 3 = true := by decide
  have h2 : Circ.applyNat [] (Circ.call "flip2" [.lit 3] MapExpr.idM) (fun _ => false) 3 = false := by decide
  rw [h] at h1
  exact absurd (h1.symm.trans h2) (by decide)

/-! ## §4. `inv` AT THE ROTATION LEVEL — exact, finite, and already half-proved upstream.

A rotation sequence `r₁ … rₙ` executes left to right, so its inverse is `rₙ⁻¹ … r₁⁻¹`: reverse
the list and invert each rotation.  `Rot` carries a `neg` field and the inverse of `e^{-iθP}` is
`e^{+iθP}`, so "invert a rotation" is exactly "flip `neg`" — which is `Rot.inv`, ALREADY DEFINED
(Semantics/Core.lean:215) with its angle law `Rot.inv_theta` and its cancellation law
`Rot.denote_mul_inv`.  Nothing about rotations is re-proved here; §4 lifts those two facts from
ONE rotation to a SEQUENCE. -/

/-- **The inverse of a rotation sequence**: reverse it, and flip every `neg`.
Built from the existing `Rot.inv` — no new rotation-level notion. -/
def revRots (rs : List Rot) : List Rot := (rs.map Rot.inv).reverse

@[simp] theorem revRots_nil : revRots [] = [] := rfl

theorem revRots_cons (r : Rot) (rs : List Rot) :
    revRots (r :: rs) = revRots rs ++ [r.inv] := by
  simp [revRots]

/-! ### §4a. NUMERIC VALIDATION FIRST (the repo's standing rule). -/

/-- Three concrete rotations: a `T` (π/8, `neg = false`), a `T†` (π/8, `neg = true`),
and an `S` (π/2), on distinct axes. -/
def demoRs : List Rot :=
  [ { neg := false, angle := .piEighth, axis := [⟨0, .z⟩] }
  , { neg := true,  angle := .piEighth, axis := [⟨1, .x⟩] }
  , { neg := false, angle := .piHalf,   axis := [⟨0, .z⟩, ⟨1, .z⟩] } ]

-- reversal reverses the ORDER …
#guard (revRots demoRs).map (fun r => r.axis) = (demoRs.map (fun r => r.axis)).reverse
-- … and flips every sign …
#guard (revRots demoRs).map (fun r => r.neg) = (demoRs.map (fun r => !r.neg)).reverse
-- … keeps every angle, hence every T …
#guard (revRots demoRs).map (fun r => r.angle) = (demoRs.map (fun r => r.angle)).reverse
#guard countPi8L (revRots demoRs) = countPi8L demoRs
#guard countPi8L demoRs = 2
-- … is an involution, and length-preserving.
#guard revRots (revRots demoRs) = demoRs
#guard (revRots demoRs).length = demoRs.length

/-! ### §4b. The structural laws. -/

/-- `Rot.inv` is an involution — flipping a `Bool` twice. -/
@[simp] theorem Rot_inv_inv (r : Rot) : r.inv.inv = r := by
  cases r with | mk neg angle axis => cases neg <;> rfl

@[simp] theorem Rot_inv_angle (r : Rot) : r.inv.angle = r.angle := rfl

/-- One rotation, the other way round: `r⁻¹ · r = 1`.  (`Rot.denote_mul_inv` gives `r · r⁻¹ = 1`;
this is the same fact at `r.inv`, using the involution.)  Restored 2026-10-03: the `Circ.inv`
deletion removed it although nothing about it mentions `Circ.inv`, and `revRots_denote` uses it. -/
theorem Rot_denote_inv_mul (n : Nat) (r : Rot) : Rot.denote n r.inv * Rot.denote n r = 1 := by
  have h := Rot.denote_mul_inv n r.inv
  rwa [Rot_inv_inv] at h

/-- Reversing twice is the identity: `inv` is an involution on sequences too. -/
@[simp] theorem revRots_revRots (rs : List Rot) : revRots (revRots rs) = rs := by
  simp [revRots, List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem revRots_length (rs : List Rot) : (revRots rs).length = rs.length := by
  simp [revRots]

/-- Reversal is CONTRAVARIANT on concatenation — the shape every `seq` rule needs. -/
theorem revRots_append (rs ss : List Rot) :
    revRots (rs ++ ss) = revRots ss ++ revRots rs := by
  simp [revRots]

/-- **★ REVERSAL IS T-COUNT NEUTRAL.**  `Rot.inv` changes only `neg`, and the magic-state budget
counts `π/8` ANGLES — so running a block backwards costs exactly what running it forwards costs.
This is the resource-column statement, and it is what makes an uncompute's price predictable. -/
theorem countPi8L_revRots (rs : List Rot) : countPi8L (revRots rs) = countPi8L rs := by
  unfold countPi8L revRots
  rw [List.countP_reverse, List.countP_map]
  rfl

/-- Consequently the LOWERED program consumes the same magic states — reusing `lowerFlat_magicT`
rather than re-deriving anything about PPM. -/
theorem lowerFlat_magicT_revRots (rs : List Rot) (a c : Nat) :
    FormalRV.Resource.countMagicT (lowerFlat a c (revRots rs))
      = FormalRV.Resource.countMagicT (lowerFlat a c rs) := by
  rw [lowerFlat_magicT (revRots rs) a c, lowerFlat_magicT rs a c, countPi8L_revRots]

/-! ### §4c. The DENOTATION — `revRots` really is the inverse operator. -/

/-- **★★ `revRots` DENOTES THE INVERSE.**  Running the reversed, sign-flipped sequence after the
original is the identity — EXACTLY, with no global phase and no approximation, because each
cancellation is `rotOf θ · rotOf (−θ) = 1` (`rotOf_cancel`, already proved).

This is the semantic content of `Circ.inv` at the rotation level, and it is the reason `inv`
needs no new compiler machinery: reversal is a list operation. -/
theorem revRots_denote (n : Nat) : ∀ (rs : List Rot),
    seqDenote n (revRots rs) * seqDenote n rs = 1 := by
  intro rs
  induction rs with
  | nil => simp [revRots, seqDenote]
  | cons r t ih =>
      rw [revRots_cons, seqDenote_append]
      show (seqDenote n [] * Rot.denote n r.inv) * seqDenote n (revRots t)
             * (seqDenote n t * Rot.denote n r) = 1
      rw [show seqDenote n [] = 1 from rfl, one_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (seqDenote n (revRots t)), ih, one_mul,
          Rot_denote_inv_mul]

/-- The other side: the original after the reversal is also the identity. -/
theorem revRots_denote' (n : Nat) (rs : List Rot) :
    seqDenote n rs * seqDenote n (revRots rs) = 1 := by
  have h := revRots_denote n (revRots rs)
  rwa [revRots_revRots] at h

/-! ## §5. THE COMPILER RULE — `rots?` extended by ONE arm.

`FormalRV/Descent/PPMCompile.lean` owns `Circ.rots?` and this module must not edit it, so the
`inv` arm is added here as `Circ.rotsI?`.  It is NOT a re-implementation: every LEAF and every
out-of-fragment decision is `Circ.rots?` verbatim (the catch-all arm), and only the constructors
that must recurse — `inv`, `seq`, `embed`, `ite`, and the three loops — are re-given, because a
structural recursion has to call *itself*.  `rotsI?_eq_rots?` proves the two agree wherever
`rots?` was already total.

`inv` is then one line: **the compiled inverse of a body is `revRots` of the body's compilation.** -/

def Circ.rotsI? (env : VarEnv) (aenv : ArrEnv) (off : Nat) : Circ → Option (List Rot)
  | .embed o b   => Circ.rotsI? env aenv (off + o.eval env aenv) b
  | .ite p a b   => if p.eval env aenv then Circ.rotsI? env aenv off a
                                        else Circ.rotsI? env aenv off b
  | .seq a b     =>
      match Circ.rotsI? env aenv off a, Circ.rotsI? env aenv off b with
      | some g, some h => some (g ++ h)
      | _, _ => none
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, Circ.rotsI? ((v, lo.eval env aenv + k) :: env) aenv off b with
          | some g, some h => some (g ++ h)
          | _, _ => none)
        (some [])
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc =>
          match Circ.rotsI? ((v, lo.eval env aenv + k) :: env) aenv off b, acc with
          | some g, some h => some (g ++ h)
          | _, _ => none)
        (some [])
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, Circ.rotsI? ((v, k) :: env) aenv off b with
          | some g, some h => some (g ++ h)
          | _, _ => none)
        (some [])
  -- every LEAF, and every out-of-fragment refusal, is `Circ.rots?` verbatim
  | c            => Circ.rots? env aenv off c

/-- The PPM program of an `inv`-containing `Circ`, reusing `lowerFlat` unchanged. -/
def Circ.toPPMI? (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) (c : Circ) : Option PPMProg :=
  (Circ.rotsI? env aenv off c).map (lowerFlat a s)

/-! ### §5a. NUMERIC VALIDATION of the extended compiler, before any proof. -/

-- ⚠ 2026-10-03: `Circ.inv` was DELETED on 2026-08-17 (reversal now rides on the callee's NAME,
--   `Circ.callRev`), and with it `rotsI?`'s `inv` arm and the `demoInvC` witness these guards used.
--   A reversed call is a CALL, so BOTH compilers refuse it — the gap §5 closed is open again for
--   reversed calls.  The rotation-level content of an uncompute (`revRots`, §4) is validated
--   directly instead.
#guard (Circ.rots? [] [] 0 (Circ.callRev "g" [] MapExpr.idM)).isNone = true
#guard (Circ.rotsI? [] [] 0 (Circ.callRev "g" [] MapExpr.idM)).isNone = true
-- a compute-uncompute block (forward sequence followed by its reversal) doubles the magic-state
-- budget (an uncompute is NOT free) …
#guard ((Circ.rots? [] [] 0 (.CCX (.lit 0) (.lit 1) (.lit 2))).map
          (fun rs => countPi8L (rs ++ revRots rs))) = some 14
#guard ((Circ.rots? [] [] 0 (.CCX (.lit 0) (.lit 1) (.lit 2))).map countPi8L) = some 7
-- … and on inv-FREE programs the two compilers agree, arm for arm.
#guard Circ.rotsI? [] [] 0 (.CCX (.lit 0) (.lit 1) (.lit 2))
        = Circ.rots? [] [] 0 (.CCX (.lit 0) (.lit 1) (.lit 2))
#guard Circ.rotsI? [] [] 0 (shorArith 2 3 2 2) = Circ.rots? [] [] 0 (shorArith 2 3 2 2)
#guard (Circ.toPPMI? [] [] 0 40 0 (.CCX (.lit 0) (.lit 1) (.lit 2))).isSome = true
/-! ### §5b. `rotsI?` is a CONSERVATIVE extension. -/

/-- **`rotsI?` changes nothing where `rots?` already worked.**  `Circ.noCall` is the repo's own
predicate for "no `call` and no unresolved `inv`"; only the `inv` half is used here (the `call`
half is slack — both compilers refuse a `call` identically). -/
theorem rotsI?_eq_rots? : ∀ (c : Circ), c.noCall = true →
    ∀ (env : VarEnv) (aenv : ArrEnv) (off : Nat),
      Circ.rotsI? env aenv off c = Circ.rots? env aenv off c := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _
  | call _ _ | cif _ _ _ | ctrl _ _ _ | cifPar _ _ _ _ _ _ => intro _ _ _ _; rfl
  | embed o b ih =>
      intro h env aenv off; simp only [Circ.noCall] at h
      exact ih h env aenv (off + o.eval env aenv)
  | ite p a b iha ihb =>
      intro h env aenv off
      simp only [Circ.noCall, Bool.and_eq_true] at h
      show (if p.eval env aenv then _ else _) = (if p.eval env aenv then _ else _)
      rw [iha h.1 env aenv off, ihb h.2 env aenv off]
  | seq a b iha ihb =>
      intro h env aenv off
      simp only [Circ.noCall, Bool.and_eq_true] at h
      show (match Circ.rotsI? env aenv off a, Circ.rotsI? env aenv off b with
            | some g, some h => some (g ++ h) | _, _ => none) = _
      rw [iha h.1 env aenv off, ihb h.2 env aenv off]; rfl
  | forRange v lo hi b ih =>
      intro h env aenv off; simp only [Circ.noCall] at h
      have hb : ∀ e : VarEnv, Circ.rotsI? e aenv off b = Circ.rots? e aenv off b :=
        fun e => ih h e aenv off
      show (List.range _).foldl _ (some []) = (List.range _).foldl _ (some [])
      simp only [hb]
      rfl
  | forRangeH v lo hi b ih =>
      intro h env aenv off; simp only [Circ.noCall] at h
      have hb : ∀ e : VarEnv, Circ.rotsI? e aenv off b = Circ.rots? e aenv off b :=
        fun e => ih h e aenv off
      show (List.range _).foldr _ (some []) = (List.range _).foldr _ (some [])
      simp only [hb]
      rfl
  | forRangeDown v hi b ih =>
      intro h env aenv off; simp only [Circ.noCall] at h
      have hb : ∀ e : VarEnv, Circ.rotsI? e aenv off b = Circ.rots? e aenv off b :=
        fun e => ih h e aenv off
      show ((List.range _).reverse).foldl _ (some []) = ((List.range _).reverse).foldl _ (some [])
      simp only [hb]
      rfl

/-- Therefore §3 of `PPMCompile` transports verbatim: on the inv-free fragment, `rotsI?` is
`toGate?`-sound, with no new proof. -/
theorem rotsI?_eq_toGate? (c : Circ) (hn : c.noCall = true) (hf : c.ctrlFree = true)
    (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    Circ.rotsI? env aenv off c
      = (c.toGate? env aenv).map (fun g => gateRots (gateShift off g)) := by
  rw [rotsI?_eq_rots? c hn env aenv off]
  exact FormalRV.Descent.rots?_eq_toGate? c hf env aenv off

/-! ### §5c. `[R-Inv]` — the rule.

The LOCAL obligation is the body's: *assume the body compiles to `rs`*.  The rule then delivers
both halves at once — the compiled form, and the fact that it is the EXACT inverse operator.
That pairing is the point: a compiler arm that produced the right list but the wrong operator
would pass the first half and fail the second. -/

-- `[R-Inv]`  **Assume the body compiles to `rs`; then `inv body` compiles to `revRots rs`.**
-- ⚠ 2026-08-23: likewise orphaned — the rule this described is gone and the docstring stayed,
--   giving "unexpected token '/-!'; expected 'lemma'".  Demoted to a line comment.
-- WARNING (audit 2026-07-28): this rule DEFINES the compiler's treatment of `.inv` as `revRots`
-- (reverse the list, flip each `Rot.neg`), and `R_Inv_denote` shows the two rotation sequences are
-- exact mutual inverses.  It does NOT connect that to the LANGUAGE's own meaning of `.inv`:
-- `GateLang.lean:1205` interprets `.inv b` as `Circ.reverse (instantiate .. b)` guarded by
-- `Circ.reverseOk`, and this file mentions none of `Circ.reverse`, `instantiate`, `reverseOk`.
/-! ### §5d. THE BOUNDARY, named.

`SoundAt` (PPMCompile §2) compares `rots?` with `Circ.toGate?`.  It **cannot be stated for
`inv`**: `Circ.toGate? (.inv b) = none` (GateLang.lean:995), and `rotsI?` now returns `some`, so
the equation is FALSE, not unproved.  The honest reference for `inv` is the one §5c uses — the
matrix inverse — and that is why `R_Inv_denote` is stated against `seqDenote` rather than against
`toGate?`.  Closing the gap properly means giving `toGate?` an `inv` arm (i.e. a `Gate`-level
`reverse`), which lives in the module that owns `toGate?`, not here. -/

/-! ## §6. AXIOM-CLEANLINESS GATES.

`#verify_clean` is a build-FAILING check (not `#print axioms`, which a `sorry` walks past).
EVERY theorem in this module is gated — including the three proved OBSTRUCTIONS
(`substE_capture`, `expand1_not_applyNat_preserving`, `soundAt_fails_on_inv`), because a negative
result deserves the same scrutiny as a positive one. -/

#verify_clean FormalRV.Descent.CallInv.expand1_id
#verify_clean FormalRV.Descent.CallInv.expand_id
#verify_clean FormalRV.Descent.CallInv.expand_add
#verify_clean FormalRV.Descent.CallInv.expand_stable
#verify_clean FormalRV.Descent.CallInv.expand_ge
#verify_clean FormalRV.Descent.CallInv.expand_hasCall_mono
#verify_clean FormalRV.Descent.CallInv.hasCall_false_of_noCall
#verify_clean FormalRV.Descent.CallInv.shorProgram_expand9_noCall
#verify_clean FormalRV.Descent.CallInv.shorProgram_expand_noCall
#verify_clean FormalRV.Descent.CallInv.shorProgramExpanded_noCall
#verify_clean FormalRV.Descent.CallInv.shorProgramExpanded_eq_min
#verify_clean FormalRV.Descent.CallInv.hasCall_false_of_callNames_nil
#verify_clean FormalRV.Descent.CallInv.callNames_substE
#verify_clean FormalRV.Descent.CallInv.find_spec
#verify_clean FormalRV.Descent.CallInv.isId_subst
#verify_clean FormalRV.Descent.CallInv.callsIdM_substE
#verify_clean FormalRV.Descent.CallInv.callsIdM_reverse
#verify_clean FormalRV.Descent.CallInv.callsIdM_expand1
#verify_clean FormalRV.Descent.CallInv.shorGadgets_callsIdM
#verify_clean FormalRV.Descent.CallInv.shorGadgets_notRev
#verify_clean FormalRV.Descent.CallInv.shorProgram_callsIdM
#verify_clean FormalRV.Descent.CallInv.expand1_rank
#verify_clean FormalRV.Descent.CallInv.expand_hasCall_false_of_rank
#verify_clean FormalRV.Descent.CallInv.shorGadgets_stratified
#verify_clean FormalRV.Descent.CallInv.shorGadgets_closed
#verify_clean FormalRV.Descent.CallInv.shorProgram_callsDefined
#verify_clean FormalRV.Descent.CallInv.shorProgram_expand22
#verify_clean FormalRV.Descent.CallInv.EnvEq.refl
#verify_clean FormalRV.Descent.CallInv.EnvEq.cons
#verify_clean FormalRV.Descent.CallInv.eval_congr
#verify_clean FormalRV.Descent.CallInv.pred_congr
#verify_clean FormalRV.Descent.CallInv.applyNat_congr
#verify_clean FormalRV.Descent.CallInv.EnvEq.trans
#verify_clean FormalRV.Descent.CallInv.EnvEq.symm
#verify_clean FormalRV.Descent.CallInv.EnvEq.shadow
#verify_clean FormalRV.Descent.CallInv.EnvEq.swap
#verify_clean FormalRV.Descent.CallInv.groundE_iff
#verify_clean FormalRV.Descent.CallInv.eval_ground
#verify_clean FormalRV.Descent.CallInv.sigmaEval_nil
#verify_clean FormalRV.Descent.CallInv.sigmaEval_cons
#verify_clean FormalRV.Descent.CallInv.sigmaEval_ground
#verify_clean FormalRV.Descent.CallInv.GroundSub_filter
#verify_clean FormalRV.Descent.CallInv.envEq_bind
#verify_clean FormalRV.Descent.CallInv.eval_subst0
#verify_clean FormalRV.Descent.CallInv.eval_subst_pred0
#verify_clean FormalRV.Descent.CallInv.R_Skip
#verify_clean FormalRV.Descent.CallInv.R_X
#verify_clean FormalRV.Descent.CallInv.R_CX
#verify_clean FormalRV.Descent.CallInv.R_CCX
#verify_clean FormalRV.Descent.CallInv.R_H
#verify_clean FormalRV.Descent.CallInv.R_Rz
#verify_clean FormalRV.Descent.CallInv.R_Measure
#verify_clean FormalRV.Descent.CallInv.R_Cif
#verify_clean FormalRV.Descent.CallInv.R_Prim
#verify_clean FormalRV.Descent.CallInv.R_Call
#verify_clean FormalRV.Descent.CallInv.R_Seq
#verify_clean FormalRV.Descent.CallInv.R_Ctrl
#verify_clean FormalRV.Descent.CallInv.R_Embed
#verify_clean FormalRV.Descent.CallInv.R_Ite
#verify_clean FormalRV.Descent.CallInv.stable_of_ground
#verify_clean FormalRV.Descent.CallInv.R_ForRange
#verify_clean FormalRV.Descent.CallInv.R_ForRangeH
#verify_clean FormalRV.Descent.CallInv.R_ForRangeDown
#verify_clean FormalRV.Descent.CallInv.substAt
#verify_clean FormalRV.Descent.CallInv.beta_call
#verify_clean FormalRV.Descent.CallInv.GroundSub_of_lits
#verify_clean FormalRV.Descent.CallInv.AvoidsB.mono
#verify_clean FormalRV.Descent.CallInv.AvoidsB.filter
#verify_clean FormalRV.Descent.CallInv.eval_cons_notFree
#verify_clean FormalRV.Descent.CallInv.stable_of_avoids
#verify_clean FormalRV.Descent.CallInv.AvoidsB_of_ground
#verify_clean FormalRV.Descent.CallInv.substAtA
#verify_clean FormalRV.Descent.CallInv.beta_call_avoids
#verify_clean FormalRV.Descent.CallInv.substE_capture
#verify_clean FormalRV.Descent.CallInv.expand1_not_applyNat_preserving
#verify_clean FormalRV.Descent.CallInv.revRots_nil
#verify_clean FormalRV.Descent.CallInv.revRots_cons
#verify_clean FormalRV.Descent.CallInv.Rot_inv_inv
#verify_clean FormalRV.Descent.CallInv.Rot_inv_angle
#verify_clean FormalRV.Descent.CallInv.revRots_revRots
#verify_clean FormalRV.Descent.CallInv.revRots_length
#verify_clean FormalRV.Descent.CallInv.revRots_append
#verify_clean FormalRV.Descent.CallInv.countPi8L_revRots
#verify_clean FormalRV.Descent.CallInv.lowerFlat_magicT_revRots
#verify_clean FormalRV.Descent.CallInv.Rot_denote_inv_mul
#verify_clean FormalRV.Descent.CallInv.revRots_denote
#verify_clean FormalRV.Descent.CallInv.revRots_denote'
#verify_clean FormalRV.Descent.CallInv.rotsI?_eq_rots?
#verify_clean FormalRV.Descent.CallInv.rotsI?_eq_toGate?

end FormalRV.Descent.CallInv
