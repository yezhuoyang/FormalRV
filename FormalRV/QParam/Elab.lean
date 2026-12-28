import FormalRV.QParam.Elab.Rules

/-!
# Elaboration semantics of `Circ`

This module defines the elaboration of the parametric circuit language `Circ` as a map `elabAt` from
`Circ` to ground `Circ`, equal to `Circ.instantiate` (`elabAt_eq_instantiate`): loops unroll, calls
inline and are placed, `ite` resolves and index expressions become literals. It proves one equation
per constructor (`elab_X`, `elab_seq`, `elab_call_placed`, `elab_forRange`, ...), the loop peel
rules, and groundness facts: ground circuits are fixed points (`elab_id_of_ground`), elaboration is
idempotent (`elab_idem`) and saturates in its fuel (`elab_saturates`, `elab_ge_of_groundAfter`). It
states no quantum fact; what an elaborated circuit does to a state is the subject of
`Circ.toBaseCom` and the exercise files.

## Two layers

Elaboration (layer 1) answers which circuit a parametric term denotes, a `Circ → Circ` question;
every declaration here has type `Circ → …` or `… → Circ`. What that circuit does to a state is
answered on the target IR by `Circ.toBaseCom` and `uc_eval` (layer 2). A gadget-correctness
theorem composes a layer-1 rule from this module with a layer-2 fact about the target.

The elaborated form is a ground `Circ`, not the target IR, so the rules are equations between
`Circ`s that compose with each other and mention no target, and layer 2 is the existing functions
on the ground fragment (`Circ.toBaseCom`, `Circ.runAt`, `Circ.cost?`). Producing `BaseCom` directly
would make every rule carry a `dim`, an offset and an `Option`, and the loop rule a statement about
`Option (BaseCom dim)` folds. "Ground" is `isGround` (§6): every index expression is a `.lit` and
no `call`, `ite` or `forRange*` node survives; `ground_of_elab` shows elaboration reaches that form
and `elab_id_of_ground` that it is a fixed point. Since `elabAt` is definitionally
`Circ.instantiate`, every rule is a theorem about `instantiate` itself, usable by its callers.

## Fuel

`Circ.instantiate` recurses on a `fuel : Nat` and at `fuel + 1` calls itself at `fuel` for every
subterm, so one syntactic level costs one fuel level: in `a ⨾ (b ⨾ (c ⨾ d))` the leaves sit at
fuels `f-1`, `f-2`, `f-3`, `f-3`, no rule is a homomorphism at a fixed fuel, and `elab_seq` reads
`(f+1) ↦ f`. At fuel 0 elaboration is the identity (`elab_fuel_zero`): it does not fail but
returns the term unelaborated, so under-fuelling is invisible here and `isGround` on the result is
the only detector. Saturation is proved for the call-free fragment, with `depth` as the bound
(`elab_saturates`, `elab_idem`, §7). No fuel bound computed from `c` alone exists in general,
because a recursive gadget (the unary QROM recursing on its address width) keeps its recursion
depth in the `GadgetEnv`; but fuel monotonicity holds for the whole language, calls and recursion
included, by induction on the fuel (§7b), given the witness that elaboration has already finished
at some fuel, which is what `isGround` provides.

`Elab.Rules` holds the first part of this development.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam

open FormalRV.QParam.GateLang
variable (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)

/-! ## §7. Fuel saturation

The question the language forces: *is there such a thing as "enough fuel"?* On the call-free
fragment, yes — and `depth` is the bound. -/

/-- **Idempotence.** Once a call-free program has been elaborated with enough fuel, elaborating the
    result again — at any fuel whatsoever, in any environment — changes nothing. -/
theorem elab_idem (c : Circ) (h : c.hasCall = false) (n : Nat) (hn : depth c ≤ n)
    (env : VarEnv) (n' : Nat) (env' : VarEnv) :
    elabAt genv aenv n' env' (elabAt genv aenv n env c) = elabAt genv aenv n env c :=
  elab_id_of_ground genv aenv _ (ground_of_elab genv aenv c h n hn env) n' env'

/-- **Fuel saturation.** For a call-free program, any two fuels at or above `depth c` give the
    literally identical elaborated circuit. Raising the fuel past `depth` is a no-op.

    This is the strongest form the language admits: it cannot be extended to programs containing
    `call`, because a gadget environment may be recursive and no measure of `c` alone bounds the
    unfolding (`Circ.expand` in `FormalRV/QParam/GateLang/CircAndGadgets.lean`). -/
theorem elab_saturates :
    ∀ (c : Circ), c.hasCall = false → ∀ (n n' : Nat), depth c ≤ n → n ≤ n' → ∀ (env : VarEnv),
      elabAt genv aenv n' env c = elabAt genv aenv n env c := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ =>
      intro _ n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      rfl
  | call nm args => intro h; simp [Circ.hasCall] at h
  | cif c b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_cif, elab_cif, ih h m m' hn (by omega) env]
  | ctrl q b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_ctrl, elab_ctrl, ih h m m' hn (by omega) env]
  | embed o b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_embed, elab_embed, ih h m m' hn (by omega) env]
  | ite p a b iha ihb =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [Circ.hasCall, Bool.or_eq_false_iff] at h
      simp only [depth] at hn
      rw [elab_ite, elab_ite]
      cases hp : p.eval env aenv
      · simp only [Bool.false_eq_true, ite_false]
        exact ihb h.2 m m' (by omega) (by omega) env
      · simp only [ite_true]
        exact iha h.1 m m' (by omega) (by omega) env
  | seq a b iha ihb =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [Circ.hasCall, Bool.or_eq_false_iff] at h
      simp only [depth] at hn
      rw [elab_seq, elab_seq, iha h.1 m m' (by omega) (by omega) env,
        ihb h.2 m m' (by omega) (by omega) env]
  | forRange v lo hi b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_forRange, elab_forRange]
      have : (fun k => elabAt genv aenv m' ((v, lo.eval env aenv + k) :: env) b)
           = (fun k => elabAt genv aenv m ((v, lo.eval env aenv + k) :: env) b) :=
        funext fun k => ih h m m' hn (by omega) _
      rw [this]
  | forRangeH v lo hi b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_forRangeH, elab_forRangeH]
      have : (fun k => elabAt genv aenv m' ((v, lo.eval env aenv + k) :: env) b)
           = (fun k => elabAt genv aenv m ((v, lo.eval env aenv + k) :: env) b) :=
        funext fun k => ih h m m' hn (by omega) _
      rw [this]
  | forRangeDown v hi b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_forRangeDown, elab_forRangeDown]
      have : (fun k => elabAt genv aenv m' ((v, k) :: env) b)
           = (fun k => elabAt genv aenv m ((v, k) :: env) b) :=
        funext fun k => ih h m m' hn (by omega) _
      rw [this]
  | cifPar v n0 c q b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_cifPar, elab_cifPar]
      simp only [ih h m m' hn (by omega)]

/-! ## §7b. Fuel monotonicity past a call

§7 answers *"is there such a thing as enough fuel?"* only on the call-free fragment, because
it inducts on the term — and at a `call` the term elaboration continues on is the callee's
substituted body, which is not a subterm of `c`. This section answers the same question for the
whole language by inducting on the **fuel**: the induction hypothesis is then available at every
circuit, so the `call` arm can use it on the inlined body. Recursion in the `GadgetEnv` costs
nothing, because no measure of `c` is ever taken.

**The hypothesis is the witness, not a measure.** `isGround (elabAt … f env c) = true` says
elaboration has already finished at fuel `f`. That is what replaces `depth c ≤ f`, and it is why
recursive gadgets are not an obstacle.

**Three weaker hypotheses are all refuted, with witnesses below.**

  1. `hasCall = false` — `elab_callFree_is_not_fuel_stable`. At fuel `0` elaboration is the identity
     (`elab_fuel_zero`), so `.X (.var "q")` is call-free and stable at `0`, yet fuel `1`
     literalises its index. Call-freedom does not imply elaborated.
  2. a fixed point at one fuel — `elab_fixedPoint_is_not_fuel_stable`. `elab_seq` spends fuel per
     depth, so `.X q ⨾ .X q` is a genuine fixed point at fuel `1` *because its subterms received
     fuel `0`* — and fuel `2` changes it.
  3. Agreement at two consecutive fuels — `elab_oneStep_stability_is_not_stability`, found while
     checking whether a cheaper certificate would do. `(.X q ⨾ .X q) ⨾ (.X q ⨾ .X q)` is unchanged
     at fuel `1` and at fuel `2`, and changes at `3`. So "it stopped moving" is not a criterion at
     any finite number of steps.

All three share one root cause: a term can be a fixed point at fuel `f` *because its subterms
received fuel `0`*. "Elaborated" is not a property any single fuel level, or any pair of them, can
witness — it has to be read off the term, which is what `isGround` does. -/

/-- `Circ.reverse` neither creates nor destroys groundness — it maps every constructor to the same
    constructor, so the `isGround` arms line up (`.seq` commutes its two conjuncts). Needed because
    a reversed call elaborates to `Circ.reverse` of the forward elaboration. -/
theorem isGround_reverse_eq : ∀ (c : Circ), isGround c.reverse = isGround c := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => rfl
  | call _ _ => rfl
  | cif c b ih => simp only [Circ.reverse, isGround, ih]
  | ctrl q b ih => simp only [Circ.reverse, isGround, ih]
  | embed o b ih => simp only [Circ.reverse, isGround, ih]
  | ite _ _ _ _ _ => rfl
  | seq a b iha ihb =>
      simp only [Circ.reverse, isGround, iha, ihb]
      exact Bool.and_comm _ _
  | forRange _ _ _ _ _ => rfl
  | forRangeH _ _ _ _ _ => rfl
  | forRangeDown _ _ _ _ => rfl
  | cifPar v n c q b ih =>
      simp only [Circ.reverse, isGround, ih]
      cases hpb : Circ.parBody b
      · have : Circ.parBody b.reverse = false := by rw [Circ.parBody_reverse]; exact hpb
        simp [parKeeps, hpb, this]
      · rw [parLeaf_reverse b hpb]

/-! ### The loop arms need cell congruence, and the converse of §6's `isGround_unroll*`

An unrolling is a fold over a function, so raising the fuel changes the function — but only at the
cells the fold actually visits. Hence `∀ k, k < n → …`: cells at or above the trip count are
unconstrained, and must be, since `unrollAsc g 0` says nothing about any `g k`. -/

theorem unrollAsc_congr : ∀ (n : Nat) {g h : Nat → Circ}, (∀ k, k < n → g k = h k) →
    unrollAsc g n = unrollAsc h n := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro g h hgh
      rw [unrollAsc_succ, unrollAsc_succ, ih (fun k hk => hgh k (by omega)), hgh n (by omega)]

theorem unrollHead_congr : ∀ (n : Nat) {g h : Nat → Circ}, (∀ k, k < n → g k = h k) →
    unrollHead g n = unrollHead h n := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro g h hgh
      rw [unrollHead_succ, unrollHead_succ, hgh 0 (by omega),
        ih (g := fun k => g (k + 1)) (h := fun k => h (k + 1))
          (fun k hk => hgh (k + 1) (by omega))]

theorem downFrom_congr : ∀ (n : Nat) {g h : Nat → Circ} (seed : Circ), (∀ k, k < n → g k = h k) →
    downFrom g seed n = downFrom h seed n := by
  intro n
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
      intro g h seed hgh
      rw [downFrom_succ, downFrom_succ, hgh n (by omega),
        ih (seed ⨾ h n) (fun k hk => hgh k (by omega))]

theorem isGround_unrollAsc_cell : ∀ (n : Nat) {g : Nat → Circ},
    isGround (unrollAsc g n) = true → ∀ k, k < n → isGround (g k) = true := by
  intro n
  induction n with
  | zero => intro _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro g h k hk
      rw [unrollAsc_succ] at h
      simp only [isGround, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk'
      · exact h.2
      · exact ih h.1 k hk'

theorem isGround_unrollHead_cell : ∀ (n : Nat) {g : Nat → Circ},
    isGround (unrollHead g n) = true → ∀ k, k < n → isGround (g k) = true := by
  intro n
  induction n with
  | zero => intro _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro g h k hk
      rw [unrollHead_succ] at h
      simp only [isGround, Bool.and_eq_true] at h
      -- the head peel exposes cell `0`, not cell `n` — the split is on `k = 0`, not `k = n`.
      cases k with
      | zero => exact h.1
      | succ j => exact ih (g := fun j => g (j + 1)) h.2 j (by omega)

/-- The descending fold has no seed-independent peel (§5 `downFrom_succ`), so the seed has to be
    generalised and read back out. -/
theorem isGround_seed_of_downFrom : ∀ (n : Nat) {g : Nat → Circ} (seed : Circ),
    isGround (downFrom g seed n) = true → isGround seed = true := by
  intro n
  induction n with
  | zero => intro _ seed h; exact h
  | succ n ih =>
      intro g seed h
      rw [downFrom_succ] at h
      have h2 := ih (g := g) (seed ⨾ g n) h
      simp only [isGround, Bool.and_eq_true] at h2
      exact h2.1

theorem isGround_downFrom_cell : ∀ (n : Nat) {g : Nat → Circ} (seed : Circ),
    isGround (downFrom g seed n) = true → ∀ k, k < n → isGround (g k) = true := by
  intro n
  induction n with
  | zero => intro _ _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro g seed h k hk
      rw [downFrom_succ] at h
      by_cases hkn : k = n
      · subst hkn
        have h2 := isGround_seed_of_downFrom (g := g) _ _ h
        simp only [isGround, Bool.and_eq_true] at h2
        exact h2.2
      · exact ih (seed ⨾ g n) h k (by omega)

/-- Fuel monotonicity for every circuit. If elaboration has reached the ground form at fuel `f`,
every larger fuel gives the identical term. There is no hypothesis on `c`: calls, recursive gadget
environments, placements and reversed calls are included.

The induction is on the fuel. At a `.call` elaboration continues on `d.body.substE …`, which is not
a subterm of `c`, so an induction on `c` has no hypothesis for it. At fuel 0 elaboration is the
identity, the hypothesis says that `c` is ground, and §6's `elab_id_of_ground` applies. -/
theorem elab_ge_of_ground (genv : GadgetEnv) (aenv : ArrEnv) :
    ∀ (f : Nat) (c : Circ) (env : VarEnv),
      isGround (elabAt genv aenv f env c) = true →
      ∀ (g : Nat), f ≤ g → elabAt genv aenv g env c = elabAt genv aenv f env c := by
  intro f
  induction f with
  | zero =>
      intro c env h g _
      rw [elab_fuel_zero] at h ⊢
      exact elab_id_of_ground genv aenv c h g env
  | succ f ih =>
      intro c env h g hg
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      have hfg : f ≤ g' := by omega
      cases c with
      | skip => rfl
      | X q => rfl
      | CX a b => rfl
      | CCX a b c => rfl
      | H q => rfl
      | Rz q k => rfl
      | measure q c => rfl
      | prim nm args => rfl
      | call n args m =>
          simp only [elabAt, Circ.instantiate] at h ⊢
          cases hfind : genv.find (if isRev n then dropRev n else n) with
          | none => rfl
          | some d =>
              simp only [hfind] at h ⊢
              cases hrev : isRev n with
              | false =>
                  simp only [hrev, Bool.false_eq_true, ite_false] at h ⊢
                  exact ih _ env h g' hfg
              | true =>
                  simp only [hrev, ite_true] at h ⊢
                  rw [isGround_reverse_eq] at h
                  exact congrArg Circ.reverse (ih _ env h g' hfg)
      | cif c b =>
          rw [elab_cif, elab_cif] at *
          simp only [isGround, Bool.and_eq_true] at h
          rw [ih b env h.2 g' hfg]
      | ctrl q b =>
          rw [elab_ctrl, elab_ctrl] at *
          simp only [isGround, Bool.and_eq_true] at h
          rw [ih b env h.2 g' hfg]
      | embed o b =>
          rw [elab_embed, elab_embed] at *
          simp only [isGround, Bool.and_eq_true] at h
          rw [ih b env h.2 g' hfg]
      | ite p a b =>
          rw [elab_ite, elab_ite] at *
          cases hp : p.eval env aenv with
          | false =>
              simp only [hp, Bool.false_eq_true, ite_false] at h ⊢
              exact ih b env h g' hfg
          | true =>
              simp only [hp, ite_true] at h ⊢
              exact ih a env h g' hfg
      | seq a b =>
          rw [elab_seq, elab_seq] at *
          simp only [isGround, Bool.and_eq_true] at h
          rw [ih a env h.1 g' hfg, ih b env h.2 g' hfg]
      | forRange v lo hi b =>
          rw [elab_forRange, elab_forRange] at *
          exact unrollAsc_congr _ (fun k hk =>
            ih b _ (isGround_unrollAsc_cell _ h k hk) g' hfg)
      | forRangeH v lo hi b =>
          rw [elab_forRangeH, elab_forRangeH] at *
          exact unrollHead_congr _ (fun k hk =>
            ih b _ (isGround_unrollHead_cell _ h k hk) g' hfg)
      | forRangeDown v hi b =>
          rw [elab_forRangeDown, elab_forRangeDown, unrollDown, unrollDown] at *
          exact downFrom_congr _ _ (fun k hk =>
            ih b _ (isGround_downFrom_cell _ _ h k hk) g' hfg)
      | cifPar v n0 c q b =>
          cases hkp : parKeeps v b
          · rw [elab_cifPar_unroll _ _ _ _ hkp, elab_cifPar_unroll _ _ _ _ hkp] at *
            refine unrollAsc_congr _ (fun k hk => ?_)
            have hc := isGround_unrollAsc_cell _ h k hk
            cases hq : q.eval ((v, k) :: env) aenv
            · simp only [Bool.false_eq_true, ite_false]
            · simp only [hq, ite_true, isGround, Bool.and_eq_true] at hc ⊢
              rw [ih b _ hc.2 g' hfg]
          · rw [elab_cifPar_keep _ _ _ _ hkp, elab_cifPar_keep _ _ _ _ hkp] at *
            simp only [isGround, Bool.and_eq_true] at h
            rw [ih b env h.2 g' hfg]

theorem elab_add_of_ground (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv) (c : Circ)
    (h : isGround (elabAt genv aenv f env c) = true) (k : Nat) :
    elabAt genv aenv (f + k) env c = elabAt genv aenv f env c :=
  elab_ge_of_ground genv aenv f c env h (f + k) (Nat.le_add_right f k)

/-- **The form a lowering consumes.** A corpus lowering is pinned to a numeral fuel (a leaf body
    must fully reduce, and `*_env_agrees_at<N>` is `rfl` only at a concrete fuel). This lifts such a
    pin to whatever fuel a CALLER's parse puts the callee at, so the numeral-vs-`F+k` distinction
    stops multiplying lemmas by call depth. -/
theorem elab_lower_ge (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv) (c t : Circ)
    (hf : elabAt genv aenv f env c = t) (ht : isGround t = true) {g : Nat} (hfg : f ≤ g) :
    elabAt genv aenv g env c = t := by
  rw [elab_ge_of_ground genv aenv f c env (by rw [hf]; exact ht) g hfg, hf]

/-- **§7b subsumes §7.** `elab_saturates` is this theorem composed with `ground_of_elab`. Recorded
    so the relationship is explicit: §7 is kept because it is the cheaper rewrite on the call-free
    fragment (no groundness witness to produce) and has live consumers — `Unitary.lean`'s
    `circUnitary?_fuel_saturates` among them — not because it proves anything §7b does not. -/
theorem elab_saturates_via_ground (genv : GadgetEnv) (aenv : ArrEnv) (c : Circ)
    (hc : c.hasCall = false) (n n' : Nat) (hn : depth c ≤ n) (hnn' : n ≤ n') (env : VarEnv) :
    elabAt genv aenv n' env c = elabAt genv aenv n env c :=
  elab_ge_of_ground genv aenv n c env (ground_of_elab genv aenv c hc n hn env) n' hnn'

/-! ### §7b′. A decidable groundness certificate

`isGround (elabAt … f env c) = true` is `rfl` at concrete parameters, but a lowering is stated at
symbolic ones, and then `elabAt` produces `unrollAsc … (bits - 0)`, a fold over `List.range` of a
stuck term, which no kernel reduction can finish. So the hypothesis of §7b cannot be computed there.
This section gives a certificate that mirrors `instantiate`'s recursion but **never evaluates an
index expression, a loop bound or a branch predicate**. Loop trip counts and branch directions
cannot affect groundness — a loop is ground iff its body is, at every binder value, and an `ite` is
ground iff both arms are — so ignoring them is sound, and it makes the certificate a function of the
gadget graph alone. It therefore decides by `rfl` at a concrete gadget library **whatever the
numeric parameters are**.

It is sound and not complete: `groundAfter` is blind to substitution, so
it cannot see that a leaf gadget called with literal arguments is ground the moment it is inlined
(`substE` puts the literals in). For example, `mmQubitSwap`'s elaboration is ground at fuel 1, and
the certificate first says `true` at 6. For such a leaf, prove `isGround` directly and use
`elab_ge_of_ground` of §7b. The certificate is meant for composite gadgets. -/

theorem isLitE_subst {e : GExpr} (σ : List (String × GExpr)) (h : isLitE e = true) :
    isLitE (e.subst σ) = true := by
  cases e <;> first | rfl | simp [isLitE] at h

theorem isGround_substE : ∀ (c : Circ) (σ : List (String × GExpr)),
    isGround c = true → isGround (c.substE σ) = true := by
  intro c
  induction c with
  | skip => intro _ _; rfl
  | X q => intro σ h; exact isLitE_subst σ h
  | CX a b => intro σ h
              simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
              exact ⟨isLitE_subst σ h.1, isLitE_subst σ h.2⟩
  | CCX a b c => intro σ h
                 simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                 exact ⟨⟨isLitE_subst σ h.1.1, isLitE_subst σ h.1.2⟩, isLitE_subst σ h.2⟩
  | H q => intro σ h; exact isLitE_subst σ h
  | Rz q k => intro σ h
              simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
              exact ⟨isLitE_subst σ h.1, isLitE_subst σ h.2⟩
  | measure q c => intro σ h
                   simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                   exact ⟨isLitE_subst σ h.1, isLitE_subst σ h.2⟩
  | prim n args => intro σ h
                   simp only [Circ.substE, isGround, List.all_eq_true] at h ⊢
                   intro x hx
                   simp only [List.mem_map] at hx
                   obtain ⟨y, hy, rfl⟩ := hx
                   exact isLitE_subst σ (h y hy)
  | call _ _ => intro _ h; simp [isGround] at h
  | cif c b ih => intro σ h
                  simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                  exact ⟨isLitE_subst σ h.1, ih σ h.2⟩
  | ctrl q b ih => intro σ h
                   simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                   exact ⟨isLitE_subst σ h.1, ih σ h.2⟩
  | embed o b ih => intro σ h
                    simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                    exact ⟨isLitE_subst σ h.1, ih σ h.2⟩
  | ite _ _ _ _ _ => intro _ h; simp [isGround] at h
  | seq a b iha ihb => intro σ h
                       simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                       exact ⟨iha σ h.1, ihb σ h.2⟩
  | forRange _ _ _ _ _ => intro _ h; simp [isGround] at h
  | forRangeH _ _ _ _ _ => intro _ h; simp [isGround] at h
  | forRangeDown _ _ _ _ => intro _ h; simp [isGround] at h
  | cifPar _ _ _ _ _ _ => intro σ h; rw [substE_of_isGround_cifPar σ h]; exact h

private theorem subst_idxVar_filter (σ : List (String × GExpr)) :
    (GExpr.var idxVar).subst (σ.filter (fun p => p.1 != idxVar)) = GExpr.var idxVar := by
  simp only [FormalRV.Core.Symbolic.NExpr.subst]
  rw [show (σ.filter (fun p => p.1 != idxVar)).find? (fun p => p.1 == idxVar) = none from by simp]

/-- `Circ.substE` substitutes the placement too (`FormalRV/QParam/GateLang/CircAndGadgets.lean`), so
    a certificate that requires `m.isId` has to know `isId` survives it. It does: `MapExpr.subst`
    filters `#i` out of the substitution before applying it, exactly so the binder cannot be
    captured. -/
theorem MapExpr_isId_subst (m : MapExpr) (σ : List (String × GExpr)) (h : m.isId = true) :
    (m.subst σ).isId = true := by
  cases m with
  | table _ => simp [MapExpr.isId] at h
  | gen e =>
      cases e with
      | var s =>
          have hs : s = idxVar := by simpa [MapExpr.isId] using h
          subst hs
          simp only [MapExpr.subst, subst_idxVar_filter, MapExpr.isId]
          rfl
      | lit _ | add _ _ | sub _ _ | mul _ _ | div _ _ | mod _ _ | pow _ _ | idx _ _
      | ifLt _ _ _ _ | tableMax _ _ => simp [MapExpr.isId] at h
      | recBand _ _ _ => simp [MapExpr.isId] at h

/-- **The certificate.** The `call` arm demands `m.isId`: at a non-identity map `Circ.place` may
    refuse and hand back the un-inlined call (`elab_call_place_refuses_is_the_identity`), which is
    not ground at any fuel. Refusing to certify a placed call is the conservative direction. -/
def groundAfter (genv : GadgetEnv) : Nat → Circ → Bool
  | 0,   c => isGround c
  | _+1, .skip => true
  | _+1, .X _ => true
  | _+1, .CX _ _ => true
  | _+1, .CCX _ _ _ => true
  | _+1, .H _ => true
  | _+1, .Rz _ _ => true
  | _+1, .measure _ _ => true
  | _+1, .prim _ _ => true
  | f+1, .seq a b => groundAfter genv f a && groundAfter genv f b
  | f+1, .ite _ a b => groundAfter genv f a && groundAfter genv f b
  | f+1, .cif _ b => groundAfter genv f b
  | f+1, .ctrl _ b => groundAfter genv f b
  | f+1, .embed _ b => groundAfter genv f b
  | f+1, .forRange _ _ _ b => groundAfter genv f b
  | f+1, .forRangeH _ _ _ b => groundAfter genv f b
  | f+1, .forRangeDown _ _ b => groundAfter genv f b
  | f+1, .cifPar _ _ _ _ b => groundAfter genv f b
  | f+1, .call n _ m =>
      match genv.find (if isRev n then dropRev n else n) with
      | some d => m.isId && groundAfter genv f d.body
      | none   => false

theorem groundAfter_substE (genv : GadgetEnv) :
    ∀ (f : Nat) (c : Circ) (σ : List (String × GExpr)),
      groundAfter genv f c = true → groundAfter genv f (c.substE σ) = true := by
  intro f
  induction f with
  | zero => intro c σ h; exact isGround_substE c σ h
  | succ f ih =>
      intro c σ h
      cases c with
      | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => rfl
      | seq a b =>
          simp only [Circ.substE, groundAfter, Bool.and_eq_true] at h ⊢
          exact ⟨ih a σ h.1, ih b σ h.2⟩
      | ite p a b =>
          simp only [Circ.substE, groundAfter, Bool.and_eq_true] at h ⊢
          exact ⟨ih a σ h.1, ih b σ h.2⟩
      | cif c b => exact ih b σ h
      | ctrl q b => exact ih b σ h
      | embed o b => exact ih b σ h
      | forRange v lo hi b => exact ih b _ h
      | forRangeH v lo hi b => exact ih b _ h
      | forRangeDown v hi b => exact ih b _ h
      | cifPar v n c q b => exact ih b _ h
      | call n args m =>
          simp only [Circ.substE, groundAfter] at h ⊢
          cases hfind : genv.find (if isRev n then dropRev n else n) with
          | none => simp only [hfind] at h; simp at h
          | some d =>
              simp only [hfind, Bool.and_eq_true] at h ⊢
              exact ⟨MapExpr_isId_subst m σ h.1, h.2⟩

/-- **The certificate is sound** — same fuel induction as `elab_ge_of_ground`. -/
theorem isGround_of_groundAfter (genv : GadgetEnv) (aenv : ArrEnv) :
    ∀ (f : Nat) (c : Circ), groundAfter genv f c = true → ∀ (env : VarEnv),
      isGround (elabAt genv aenv f env c) = true := by
  intro f
  induction f with
  | zero => intro c h env; rw [elab_fuel_zero]; exact h
  | succ f ih =>
      intro c h env
      cases c with
      | skip => rfl
      | X q => rfl
      | CX a b => rfl
      | CCX a b c => rfl
      | H q => rfl
      | Rz q k => rfl
      | measure q c => rfl
      | prim nm args =>
          rw [elab_prim]
          simp only [isGround, List.all_eq_true, List.mem_map]
          rintro x ⟨y, _, rfl⟩
          rfl
      | seq a b =>
          simp only [groundAfter, Bool.and_eq_true] at h
          rw [elab_seq]
          simp only [isGround, Bool.and_eq_true]
          exact ⟨ih a h.1 env, ih b h.2 env⟩
      | ite p a b =>
          simp only [groundAfter, Bool.and_eq_true] at h
          rw [elab_ite]
          cases hp : p.eval env aenv
          · simp only [Bool.false_eq_true, ite_false]; exact ih b h.2 env
          · simp only [ite_true]; exact ih a h.1 env
      | cif c b =>
          rw [elab_cif]
          simp only [isGround, Bool.and_eq_true]
          exact ⟨isLitE_lit _, ih b h env⟩
      | ctrl q b =>
          rw [elab_ctrl]
          simp only [isGround, Bool.and_eq_true]
          exact ⟨isLitE_lit _, ih b h env⟩
      | embed o b =>
          rw [elab_embed]
          simp only [isGround, Bool.and_eq_true]
          exact ⟨isLitE_lit _, ih b h env⟩
      | forRange v lo hi b =>
          rw [elab_forRange]
          exact isGround_unrollAsc (fun k => ih b h _) _
      | forRangeH v lo hi b =>
          rw [elab_forRangeH]
          exact isGround_unrollHead (fun k => ih b h _) _
      | forRangeDown v hi b =>
          rw [elab_forRangeDown]
          exact isGround_unrollDown (fun k => ih b h _) _
      | cifPar v n0 c q b =>
          cases hkp : parKeeps v b
          · rw [elab_cifPar_unroll _ _ _ _ hkp]
            refine isGround_unrollAsc (g := fun k => if q.eval ((v, k) :: env) aenv
                then .cif (.lit (c.eval ((v, k) :: env) aenv))
                (elabAt genv aenv f ((v, k) :: env) b) else .skip) (fun k => ?_) _
            cases hq : q.eval ((v, k) :: env) aenv
            · simp [isGround]
            · simp only [ite_true, isGround, Bool.and_eq_true]
              exact ⟨isLitE_lit _, ih b h _⟩
          · rw [elab_cifPar_keep _ _ _ _ hkp]
            exact isGround_parNode v _ _ (fun k => q.eval ((v, k) :: env) aenv) _
              (parKeeps_elab genv aenv v f env b hkp) (ih b h env)
      | call n args m =>
          simp only [groundAfter] at h
          simp only [elabAt, Circ.instantiate]
          cases hfind : genv.find (if isRev n then dropRev n else n) with
          | none => rw [hfind] at h; simp at h
          | some d =>
              rw [hfind] at h
              simp only [Bool.and_eq_true] at h
              simp only [h.1, ite_true]
              have hb : isGround (elabAt genv aenv f env
                  (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))))
                  = true := ih _ (groundAfter_substE genv f d.body _ h.2) env
              cases hrev : isRev n with
              | false => simp only [Bool.false_eq_true, ite_false]; exact hb
              | true =>
                  simp only [ite_true]
                  rw [isGround_reverse_eq]
                  exact hb

/-- **The turnkey form.** Both side conditions are `rfl` at a concrete gadget library, at
    symbolic numeric parameters. This is the one a corpus row should reach for. -/
theorem elab_ge_of_groundAfter (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (c : Circ) (h : groundAfter genv f c = true) {g : Nat} (hfg : f ≤ g) :
    elabAt genv aenv g env c = elabAt genv aenv f env c :=
  elab_ge_of_ground genv aenv f c env (isGround_of_groundAfter genv aenv f c h env) g hfg

/-! ### §7b″. The refuted shapes, as theorems -/

/-- Refutation 1: call-freedom is not enough. `X q` at a variable `q` has no call but is not ground,
and fuels 0 and 1 give different terms, so `isGround` in §7b cannot be weakened to
`hasCall = false`. -/
theorem elab_callFree_is_not_fuel_stable :
    (Circ.X (GExpr.var "q")).hasCall = false
    ∧ isGround (Circ.X (GExpr.var "q")) = false
    ∧ ∀ (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv),
        elabAt genv aenv 1 env (Circ.X (GExpr.var "q"))
          ≠ elabAt genv aenv 0 env (Circ.X (GExpr.var "q")) := by
  refine ⟨rfl, rfl, ?_⟩
  intro genv aenv env h
  have h' : Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv)) = Circ.X (GExpr.var "q") := h
  injection h' with h1
  exact GExpr.noConfusion h1

/-- **Refutation 2 — a fixed point at one fuel is not stability.** `isGround` is `false` here, which
    is exactly why §7b survives the counterexample. -/
theorem elab_fixedPoint_is_not_fuel_stable :
    isGround (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")) = false
    ∧ ∀ (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv),
        elabAt genv aenv 1 env (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            = (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
        ∧ elabAt genv aenv 2 env (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ≠ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")) := by
  refine ⟨rfl, ?_⟩
  intro genv aenv env
  refine ⟨rfl, ?_⟩
  intro h
  have h' : (Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv))
             ⨾ Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv)))
          = (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")) := h
  injection h' with h1 _
  injection h1 with h2
  exact GExpr.noConfusion h2

/-- **Refutation 3 — agreement at two consecutive fuels is not stability either.** The natural
    third guess, and the cheapest imaginable certificate: "elaborate at `f` and `f+1`; if they
    agree, stop". Nesting the previous counterexample one level deeper defeats it — this term is
    unchanged at fuel `1` and `2`, and changes at `3`. Stacking `k` levels defeats any fixed number
    of steps, so no finite agreement test can replace reading the term. -/
theorem elab_oneStep_stability_is_not_stability :
    ∀ (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv),
      elabAt genv aenv 1 env
          ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")))
        = ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")))
      ∧ elabAt genv aenv 2 env
          ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")))
        = ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")))
      ∧ elabAt genv aenv 3 env
          ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")))
        ≠ ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))) := by
  intro genv aenv env
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have h' : ((Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv))
              ⨾ Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv)))
             ⨾ (Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv))
              ⨾ Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv))))
          = ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
             ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))) := h
  injection h' with h1 _
  injection h1 with h2 _
  injection h2 with h3
  exact GExpr.noConfusion h3

/-! ### §7b‴. Anti-vacuity — the hypothesis is satisfiable on a program with a call -/

private def demoGenv : GadgetEnv :=
  [{ name := "g", params := ["i"], body := Circ.X (GExpr.var "i") }]

/-- The hypothesis of §7b holds for a program with a call. `elab_saturates` cannot be applied to
    this program at all (`hasCall = true` is its excluded case), and §7b lifts its fuel-2
    elaboration to every larger fuel. -/
theorem elab_ge_of_ground_is_satisfiable_with_a_call :
    (Circ.call "g" [GExpr.lit 3] MapExpr.idM).hasCall = true
    ∧ isGround (elabAt demoGenv [] 2 [] (Circ.call "g" [GExpr.lit 3] MapExpr.idM)) = true
    ∧ ∀ (F : Nat), 2 ≤ F →
        elabAt demoGenv [] F [] (Circ.call "g" [GExpr.lit 3] MapExpr.idM)
          = Circ.X (GExpr.lit 3) := by
  refine ⟨rfl, rfl, ?_⟩
  intro F hF
  exact elab_lower_ge demoGenv [] 2 [] _ _ rfl rfl hF

/-- And the certificate is not vacuous either — it says `true` where it should and `false` where
    it should, on the same program. A certificate that never fired would pass every gate. -/
theorem groundAfter_is_not_vacuous :
    groundAfter demoGenv 2 (Circ.call "g" [GExpr.lit 3] MapExpr.idM) = true
    ∧ groundAfter demoGenv 0 (Circ.call "g" [GExpr.lit 3] MapExpr.idM) = false := ⟨rfl, rfl⟩

end FormalRV.QParam

#verify_clean FormalRV.QParam.elabAt_eq_instantiate
#verify_clean FormalRV.QParam.elab_fuel_zero
#verify_clean FormalRV.QParam.elab_skip
#verify_clean FormalRV.QParam.elab_X
#verify_clean FormalRV.QParam.elab_CX
#verify_clean FormalRV.QParam.elab_CCX
#verify_clean FormalRV.QParam.elab_H
#verify_clean FormalRV.QParam.elab_Rz
#verify_clean FormalRV.QParam.elab_measure
#verify_clean FormalRV.QParam.elab_prim
#verify_clean FormalRV.QParam.elab_seq
#verify_clean FormalRV.QParam.elab_embed
#verify_clean FormalRV.QParam.elab_ctrl
#verify_clean FormalRV.QParam.elab_cif
#verify_clean FormalRV.QParam.elab_ite
#verify_clean FormalRV.QParam.elab_ite_true
#verify_clean FormalRV.QParam.elab_ite_false
#verify_clean FormalRV.QParam.elab_call
#verify_clean FormalRV.QParam.elab_call_idM
#verify_clean FormalRV.QParam.elab_call_placed
#verify_clean FormalRV.QParam.elab_call_place_refuses_is_the_identity
#verify_clean FormalRV.QParam.elab_call_place_refuses_is_not_ground
#verify_clean FormalRV.QParam.elab_call_unknown
#verify_clean FormalRV.QParam.elab_embed_is_not_flattened
#verify_clean FormalRV.QParam.depth_substE
#verify_clean FormalRV.QParam.elab_forRange_peel
#verify_clean FormalRV.QParam.elab_forRange
#verify_clean FormalRV.QParam.elab_forRangeH
#verify_clean FormalRV.QParam.elab_forRangeDown
#verify_clean FormalRV.QParam.unrollAsc_zero
#verify_clean FormalRV.QParam.unrollHead_zero
#verify_clean FormalRV.QParam.unrollDown_zero
#verify_clean FormalRV.QParam.unrollAsc_succ
#verify_clean FormalRV.QParam.unrollHead_succ
#verify_clean FormalRV.QParam.downFrom_succ
#verify_clean FormalRV.QParam.unrollDown_succ
#verify_clean FormalRV.QParam.unrollAsc_map
#verify_clean FormalRV.QParam.unrollAsc_ne_unrollHead
#verify_clean FormalRV.QParam.depth_pos
#verify_clean FormalRV.QParam.isLitE_lit
#verify_clean FormalRV.QParam.lit_eval_of_isLitE
#verify_clean FormalRV.QParam.map_lit_eval_of_all
#verify_clean FormalRV.QParam.elab_id_of_ground
#verify_clean FormalRV.QParam.isGround_unrollAsc
#verify_clean FormalRV.QParam.isGround_unrollHead
#verify_clean FormalRV.QParam.isGround_downFrom
#verify_clean FormalRV.QParam.isGround_unrollDown
#verify_clean FormalRV.QParam.isGround_reverse
#verify_clean FormalRV.QParam.ground_of_elab
#verify_clean FormalRV.QParam.elab_idem
#verify_clean FormalRV.QParam.elab_saturates

-- §7b — fuel monotonicity past a call
#verify_clean FormalRV.QParam.isGround_reverse_eq
#verify_clean FormalRV.QParam.unrollAsc_congr
#verify_clean FormalRV.QParam.unrollHead_congr
#verify_clean FormalRV.QParam.downFrom_congr
#verify_clean FormalRV.QParam.isGround_unrollAsc_cell
#verify_clean FormalRV.QParam.isGround_unrollHead_cell
#verify_clean FormalRV.QParam.isGround_seed_of_downFrom
#verify_clean FormalRV.QParam.isGround_downFrom_cell
#verify_clean FormalRV.QParam.elab_ge_of_ground
#verify_clean FormalRV.QParam.elab_add_of_ground
#verify_clean FormalRV.QParam.elab_lower_ge
#verify_clean FormalRV.QParam.elab_saturates_via_ground
#verify_clean FormalRV.QParam.isLitE_subst
#verify_clean FormalRV.QParam.isGround_substE
#verify_clean FormalRV.QParam.MapExpr_isId_subst
#verify_clean FormalRV.QParam.groundAfter_substE
#verify_clean FormalRV.QParam.isGround_of_groundAfter
#verify_clean FormalRV.QParam.elab_ge_of_groundAfter
#verify_clean FormalRV.QParam.elab_callFree_is_not_fuel_stable
#verify_clean FormalRV.QParam.elab_fixedPoint_is_not_fuel_stable
#verify_clean FormalRV.QParam.elab_oneStep_stability_is_not_stability
#verify_clean FormalRV.QParam.elab_ge_of_ground_is_satisfiable_with_a_call
#verify_clean FormalRV.QParam.groundAfter_is_not_vacuous
