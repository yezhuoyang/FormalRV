/-
  FormalRV.Shor.ProgramAdapters.CircGround
  ════════════════════════════════════════
  TRANSLATION tier.  ★★★ **After `instantiate`, the bit-value rail stops lying.**

  ## The defect this repairs

  `Circ.applyNat` (`GateLang.lean:238`) takes a `VarEnv` but NO `ArrEnv`.  Every index expression
  inside it is evaluated at the EMPTY array environment, so a table read `Tanf[i]` silently
  evaluates to `0`.  For the Gidney-2025 power-product cascade that is fatal in a way no guard
  catches: the cascade's body is

      ite (testBit (idx "Tanf" (tOff + S)) jOut) (CX …) skip

  and with `Tanf[·] = 0` every `testBit` is `false`, so EVERY arm selects `skip`.  On the
  `applyNat` rail the frozen cascade is the IDENTITY.  A "value theorem" stated directly on that
  AST is therefore about a circuit that does nothing — the failure mode recorded in
  `g25-ast-program-has-no-semantics`.

  ## The repair

  `Circ.instantiate` (`GateLang.lean:1164`) evaluates every `GExpr` AT THE REAL `aenv` and emits
  `.lit`:  `.X q ↦ .X (.lit (q.eval env aenv))`, `.CX a b ↦ .CX (.lit _) (.lit _)`, and so on for
  all eighteen arms.  It also RESOLVES every `ite` and UNROLLS every loop.  So its image consists
  of circuits in which no expression can still consult an environment of either kind.  §1 names
  that image (`ground`), §2 proves it really is environment-blind, §3 proves `instantiate` lands
  in it, and §4 is the payoff:

      ground c → basisDefined c → classicalFree c →
        Circ.denote env aenv c s = (Circ.applyNat env' c s.1, s.2)          -- for ALL env, env', aenv

  i.e. **on an instantiated circuit the bit-value rail and the density-facing `denote` rail agree,
  and neither environment matters.**  That is the licence to state a value theorem on
  `Circ.applyNat (Circ.instantiate …)` and have it mean something about the frozen program.

  ## Scope — what this does NOT say

  * It says nothing about a circuit BEFORE instantiation.  `ground` is false for every `call`,
    `ite`, `inv` and loop, so the frozen parametric program does not satisfy it; the instantiated
    one does.  That asymmetry is the content.
  * `instantiate` at the WRONG `aenv` produces a perfectly `ground` circuit that computes
    something else — §5's negative control exhibits exactly that, and it is the reason
    `GE2021Paper.lean:1377-1382` warns that instantiation DESTROYS the evidence of an unbound
    table.  Groundness is a licence to reason, not a certificate of correctness.

  ## Reuse — and what this is NOT a duplicate of

  `ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined` (`:236`) already removes the `aenv = []`
  restriction from `CircIR.denote_eq_applyNat`.  This module supplies the missing half — that a
  ground circuit's `applyNatDefined` guard is discharged and its `VarEnv` is irrelevant too — and
  composes the two.  Nothing here re-proves an eighteen-arm induction that already exists.

  ⚠ **Two neighbouring `ground` vocabularies exist; they are NOT the same and neither subsumes the
  other.**  Checked, not assumed:

  * `Descent.CallInv.GroundE e := (e.freeVars []).isEmpty` (`CallInv.lean:588`) means *no free
    VARIABLES*.  It does **not** exclude a table read: `GExpr.idx "T" (.lit 0)` has
    `freeVars [] = []`, so it is `GroundE`, and `CallInv.eval_ground` accordingly quantifies over
    two `VarEnv`s at ONE FIXED `aenv`.  That is the substitution/capture story.
  * `isLitE` here means *is a `.lit`*, which is strictly stronger and gives independence from BOTH
    environments at once — which is what a table-driven gadget needs and what `GroundE` cannot
    provide.
  * `ArrEnvIrrelevance.gexpr_eval_congr` is the complementary half (`arrSyms = []`, two `aenv`s at
    one fixed `env`).

  `isLitE_eval` is the conjunction of those two directions, restricted to literals.  Similarly
  `applyNat_env_congr` here is NOT `CallInv.applyNat_congr`: that one hypothesises `EnvEq e₁ e₂`
  (a condition on the ENVIRONMENTS, false for arbitrary pairs); this one hypothesises `ground c`
  (a condition on the CIRCUIT) and then allows arbitrary environments.  Neither implies the other.
-/
import FormalRV.QParam.GateLang
import FormalRV.QParam.Elab
import FormalRV.QParam.EmbedIsAMap
import FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircGround

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. The image of `instantiate` -/

/-- An index expression that is a LITERAL — the only `GExpr` shape `instantiate` emits. -/
def isLitE : GExpr → Bool
  | .lit _ => true
  | _      => false

/-- **Ground**: a fully resolved, concrete circuit.  Every index expression is a literal, and no
    `call`, `ite`, loop or `inv` survives.

    This is exactly `Circ.instantiate`'s image (§3).  It is deliberately a `Bool`-valued
    *syntactic* predicate, so it is `rfl`-checkable on a concrete emitted term. -/
def ground : Circ → Bool
  | .skip                        => true
  | .X q                         => isLitE q
  | .H q                         => isLitE q
  | .CX a b                      => isLitE a && isLitE b
  | .Rz a b                      => isLitE a && isLitE b
  | .measure a b                 => isLitE a && isLitE b
  | .CCX a b c                   => isLitE a && isLitE b && isLitE c
  | .cif c b                     => isLitE c && ground b
  | .ctrl c b                    => isLitE c && ground b
  | .embed c b                   => isLitE c && ground b
  | .seq a b                     => ground a && ground b
  | .prim _ args                 => args.all isLitE
  | .call _ _ _                    => false
  | .ite _ _ _                   => false
  | .forRange _ _ _ _            => false
  | .forRangeH _ _ _ _           => false
  | .forRangeDown _ _ _          => false
  -- ★ the ground record parity is the node `instantiate` keeps for an admitted parity (the arm of
  --   `FormalRV.QParam.isGround`): a literal count, the record index and the selection as literal
  --   tables over the binder, and a ground parity-leaf body that does not read the binder.
  | .cifPar v n c q b            =>
      isLitE n &&
      c == GExpr.parTable v 0 ((List.range (n.eval [] [])).map fun k => c.eval [(v, k)] []) &&
      q == .nonzero (GExpr.parTable v 0 ((List.range (n.eval [] [])).map fun k =>
        if q.eval [(v, k)] [] then 1 else 0)) &&
      FormalRV.QParam.parKeeps v b && ground b

/-- Structural depth — the fuel `instantiate` needs.  `call` and `prim` are leaves here because
    `instantiate` does not descend through a `prim`, and a `call` is excluded by hypothesis. -/
def depth : Circ → Nat
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ | .H _ | .Rz _ _ | .measure _ _
  | .prim _ _ | .call _ _ _        => 0
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => depth b + 1
  | .ite _ a b | .seq a b        => max (depth a) (depth b) + 1
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => depth b + 1

/-! ## §2. A ground circuit is blind to BOTH environments -/

/-- A literal evaluates to itself under every variable AND array environment. -/
theorem isLitE_eval : ∀ (e : GExpr), isLitE e = true →
    ∀ (env env' : VarEnv) (aenv aenv' : ArrEnv), e.eval env aenv = e.eval env' aenv' := by
  intro e h env env' aenv aenv'
  cases e with
  | lit n   => rfl
  | var s   => simp [isLitE] at h
  | add a b => simp [isLitE] at h
  | sub a b => simp [isLitE] at h
  | mul a b => simp [isLitE] at h
  | div a b => simp [isLitE] at h
  | pow a b => simp [isLitE] at h
  | mod a b => simp [isLitE] at h
  | idx n i => simp [isLitE] at h
  -- ⚠ `ifLt` (GExpr's 4-ary conditional, `edf17cd6`) is not a literal either, so this arm is
  --   FORCED by `isLitE`'s catch-all — there is no semantic choice being made here.
  | tableMax n i => simp [isLitE] at h
  -- ⚠ `ifLt` (GExpr's 4-ary conditional, `edf17cd6`) is not a literal either, so this arm is
  --   FORCED by `isLitE`'s catch-all — there is no semantic choice being made here.
  | ifLt x y a b => simp [isLitE] at h
  | recBand lo hi st => simp [isLitE] at h

/-- A literal names no array. -/
theorem isLitE_arrSyms : ∀ (e : GExpr), isLitE e = true → e.arrSyms = [] := by
  intro e h
  cases e with
  | lit n   => rfl
  | var s   => simp [isLitE] at h
  | add a b => simp [isLitE] at h
  | sub a b => simp [isLitE] at h
  | mul a b => simp [isLitE] at h
  | div a b => simp [isLitE] at h
  | pow a b => simp [isLitE] at h
  | mod a b => simp [isLitE] at h
  | idx n i => simp [isLitE] at h
  -- ⚠ `ifLt` (GExpr's 4-ary conditional, `edf17cd6`) is not a literal either, so this arm is
  --   FORCED by `isLitE`'s catch-all — there is no semantic choice being made here.
  | tableMax n i => simp [isLitE] at h
  -- ⚠ `ifLt` (GExpr's 4-ary conditional, `edf17cd6`) is not a literal either, so this arm is
  --   FORCED by `isLitE`'s catch-all — there is no semantic choice being made here.
  | ifLt x y a b => simp [isLitE] at h
  | recBand lo hi st => simp [isLitE] at h

/-- A literal has no free variables, under any binder set. -/
theorem isLitE_freeVars : ∀ (e : GExpr), isLitE e = true →
    ∀ (bound : List String), e.freeVars bound = [] := by
  intro e h bound
  cases e with
  | lit n   => rfl
  | var s   => simp [isLitE] at h
  | add a b => simp [isLitE] at h
  | sub a b => simp [isLitE] at h
  | mul a b => simp [isLitE] at h
  | div a b => simp [isLitE] at h
  | pow a b => simp [isLitE] at h
  | mod a b => simp [isLitE] at h
  | idx n i => simp [isLitE] at h
  -- ⚠ `ifLt` (GExpr's 4-ary conditional, `edf17cd6`) is not a literal either, so this arm is
  --   FORCED by `isLitE`'s catch-all — there is no semantic choice being made here.
  | tableMax n i => simp [isLitE] at h
  -- ⚠ `ifLt` (GExpr's 4-ary conditional, `edf17cd6`) is not a literal either, so this arm is
  --   FORCED by `isLitE`'s catch-all — there is no semantic choice being made here.
  | ifLt x y a b => simp [isLitE] at h
  | recBand lo hi st => simp [isLitE] at h

private theorem flatten_arrSyms_nil : ∀ (args : List GExpr), args.all isLitE = true →
    (args.map GExpr.arrSyms).flatten = [] := by
  intro args
  induction args with
  | nil => intro _; rfl
  | cons x xs ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true] at h
      show x.arrSyms ++ (xs.map GExpr.arrSyms).flatten = []
      rw [isLitE_arrSyms x h.1, ih h.2]
      rfl

private theorem flatten_freeVars_nil : ∀ (args : List GExpr), args.all isLitE = true →
    ∀ (bound : List String), (args.map (fun e => e.freeVars bound)).flatten = [] := by
  intro args
  induction args with
  | nil => intro _ _; rfl
  | cons x xs ih =>
      intro h bound
      simp only [List.all_cons, Bool.and_eq_true] at h
      show x.freeVars bound ++ (xs.map (fun e => e.freeVars bound)).flatten = []
      rw [isLitE_freeVars x h.1 bound, ih h.2 bound]
      rfl

/-! ### The ground record parity -/

/-- A table names only its binder. -/
theorem parTable_freeVars (v : String) (bound : List String) :
    ∀ (i : Nat) (rs : List Nat), (GExpr.parTable v i rs).freeVars (v :: bound) = []
  | _, [] => rfl
  | i, _ :: rs => by
      simp only [GExpr.parTable, FormalRV.Symbolic.NExpr.freeVars,
        parTable_freeVars v bound (i + 1) rs]
      simp

/-- A table reads no array. -/
theorem parTable_arrSyms (v : String) :
    ∀ (i : Nat) (rs : List Nat), (GExpr.parTable v i rs).arrSyms = []
  | _, [] => rfl
  | i, _ :: rs => by
      simp only [GExpr.parTable, FormalRV.Symbolic.NExpr.arrSyms, parTable_arrSyms v (i + 1) rs]
      rfl

/-- What a ground record parity is made of. -/
theorem ground_cifPar_parts {v : String} {n c : GExpr} {q : GPred} {b : Circ}
    (h : ground (.cifPar v n c q b) = true) :
    isLitE n = true ∧
    c = GExpr.parTable v 0 ((List.range (n.eval [] [])).map fun k => c.eval [(v, k)] []) ∧
    q = .nonzero (GExpr.parTable v 0 ((List.range (n.eval [] [])).map fun k =>
      if q.eval [(v, k)] [] then 1 else 0)) ∧
    FormalRV.QParam.parKeeps v b = true ∧ ground b = true := by
  simp only [ground, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn, hc⟩, hq⟩, hk⟩, hb⟩ := h
  exact ⟨hn, hc, hq, by simpa [FormalRV.QParam.parKeeps, Bool.and_eq_true] using hk, hb⟩

/-- The node `instantiate` keeps is ground whenever its body is. -/
theorem ground_parNode (v : String) (N : Nat) (fc : Nat → Nat) (fq : Nat → Bool) (B : Circ)
    (hk : FormalRV.QParam.parKeeps v B = true) (hB : ground B = true) :
    ground (.cifPar v (.lit N) (GExpr.parTable v 0 ((List.range N).map fc))
      (.nonzero (GExpr.parTable v 0 ((List.range N).map fun k => if fq k then 1 else 0))) B)
      = true := by
  have hc := FormalRV.QParam.parTable_map_self v N ((List.range N).map fc) (by simp)
  have hq := FormalRV.QParam.parTable_map_sel v N fq
  simp only [ground, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨rfl, ?_⟩, ?_⟩, by simpa [FormalRV.QParam.parKeeps, Bool.and_eq_true] using hk⟩, hB⟩
  · show _ = GExpr.parTable v 0 ((List.range N).map fun k =>
        (GExpr.parTable v 0 ((List.range N).map fc)).eval [(v, k)] [])
    rw [hc]
  · show _ = GPred.nonzero (GExpr.parTable v 0 ((List.range N).map fun k =>
        if (GPred.nonzero (GExpr.parTable v 0 ((List.range N).map fun j => if fq j then 1 else 0))).eval
          [(v, k)] [] then 1 else 0))
    rw [hq]

/-- **A ground circuit names no array** — so `applyNatDefined`'s `arrSyms.isEmpty` conjunct is
    automatic on the image of `instantiate`. -/
theorem ground_arrSyms : ∀ (c : Circ), ground c = true → c.arrSyms = [] := by
  intro c
  induction c with
  | skip => intro _; rfl
  | X q => intro h; exact isLitE_arrSyms q h
  | H q => intro h; exact isLitE_arrSyms q h
  | CX a b =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show a.arrSyms ++ b.arrSyms = []
      rw [isLitE_arrSyms a h.1, isLitE_arrSyms b h.2]; rfl
  | Rz a b =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show a.arrSyms ++ b.arrSyms = []
      rw [isLitE_arrSyms a h.1, isLitE_arrSyms b h.2]; rfl
  | measure a b =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show a.arrSyms ++ b.arrSyms = []
      rw [isLitE_arrSyms a h.1, isLitE_arrSyms b h.2]; rfl
  | CCX a b c =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show a.arrSyms ++ b.arrSyms ++ c.arrSyms = []
      rw [isLitE_arrSyms a h.1.1, isLitE_arrSyms b h.1.2, isLitE_arrSyms c h.2]; rfl
  | cif c b ih =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show c.arrSyms ++ b.arrSyms = []
      rw [isLitE_arrSyms c h.1, ih h.2]; rfl
  | ctrl c b ih =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show c.arrSyms ++ b.arrSyms = []
      rw [isLitE_arrSyms c h.1, ih h.2]; rfl
  | embed c b ih =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show c.arrSyms ++ b.arrSyms = []
      rw [isLitE_arrSyms c h.1, ih h.2]; rfl
  | seq a b iha ihb =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show a.arrSyms ++ b.arrSyms = []
      rw [iha h.1, ihb h.2]; rfl
  | prim n args =>
      intro h
      simp only [ground] at h
      exact flatten_arrSyms_nil args h
  | call n args => intro h; simp [ground] at h
  | ite p a b _ _ => intro h; simp [ground] at h
  | forRange v lo hi b _ => intro h; simp [ground] at h
  | forRangeH v lo hi b _ => intro h; simp [ground] at h
  | forRangeDown v hi b _ => intro h; simp [ground] at h
  | cifPar v n c q b ih =>
      intro h
      obtain ⟨hn, hc, hq, -, hb⟩ := ground_cifPar_parts h
      show n.arrSyms ++ c.arrSyms ++ q.arrSyms ++ b.arrSyms = []
      rw [isLitE_arrSyms n hn, ih hb, hc, hq]
      simp [GPred.arrSyms, parTable_arrSyms]

/-- **A ground circuit has no free variables** — the link into the language's OWN scoping
    vocabulary, so `ground` is not an orphan predicate.

    ⚠ Combined with `ground_arrSyms` this gives `Circ.wellScoped [] []` (`GateLang.lean:789`) in
    ONE direction only.  `wellScoped [] []` is strictly weaker: it admits `X (add (lit 1) (lit 2))`,
    which is closed but not literal and therefore outside `instantiate`'s image.
    `wellScoped_is_strictly_weaker` (§6) exhibits the separating circuit. -/
theorem ground_freeVars : ∀ (c : Circ), ground c = true →
    ∀ (bound : List String), c.freeVars bound = [] := by
  intro c
  induction c with
  | skip => intro _ _; rfl
  | X q => intro h bound; exact isLitE_freeVars q h bound
  | H q => intro h bound; exact isLitE_freeVars q h bound
  | CX a b =>
      intro h bound
      simp only [ground, Bool.and_eq_true] at h
      show a.freeVars bound ++ b.freeVars bound = []
      rw [isLitE_freeVars a h.1 bound, isLitE_freeVars b h.2 bound]; rfl
  | Rz a b =>
      intro h bound
      simp only [ground, Bool.and_eq_true] at h
      show a.freeVars bound ++ b.freeVars bound = []
      rw [isLitE_freeVars a h.1 bound, isLitE_freeVars b h.2 bound]; rfl
  | measure a b =>
      intro h bound
      simp only [ground, Bool.and_eq_true] at h
      show a.freeVars bound ++ b.freeVars bound = []
      rw [isLitE_freeVars a h.1 bound, isLitE_freeVars b h.2 bound]; rfl
  | CCX a b c =>
      intro h bound
      simp only [ground, Bool.and_eq_true] at h
      show a.freeVars bound ++ b.freeVars bound ++ c.freeVars bound = []
      rw [isLitE_freeVars a h.1.1 bound, isLitE_freeVars b h.1.2 bound,
        isLitE_freeVars c h.2 bound]; rfl
  | cif c b ih =>
      intro h bound
      simp only [ground, Bool.and_eq_true] at h
      show c.freeVars bound ++ b.freeVars bound = []
      rw [isLitE_freeVars c h.1 bound, ih h.2 bound]; rfl
  | ctrl c b ih =>
      intro h bound
      simp only [ground, Bool.and_eq_true] at h
      show c.freeVars bound ++ b.freeVars bound = []
      rw [isLitE_freeVars c h.1 bound, ih h.2 bound]; rfl
  | embed c b ih =>
      intro h bound
      simp only [ground, Bool.and_eq_true] at h
      show c.freeVars bound ++ b.freeVars bound = []
      rw [isLitE_freeVars c h.1 bound, ih h.2 bound]; rfl
  | seq a b iha ihb =>
      intro h bound
      simp only [ground, Bool.and_eq_true] at h
      show a.freeVars bound ++ b.freeVars bound = []
      rw [iha h.1 bound, ihb h.2 bound]; rfl
  | prim n args =>
      intro h bound
      simp only [ground] at h
      exact flatten_freeVars_nil args h bound
  | call n args => intro h; simp [ground] at h
  | ite p a b _ _ => intro h; simp [ground] at h
  | forRange v lo hi b _ => intro h; simp [ground] at h
  | forRangeH v lo hi b _ => intro h; simp [ground] at h
  | forRangeDown v hi b _ => intro h; simp [ground] at h
  | cifPar v n c q b ih =>
      intro h bound
      obtain ⟨hn, hc, hq, -, hb⟩ := ground_cifPar_parts h
      show n.freeVars bound ++ c.freeVars (v :: bound) ++ q.freeVars (v :: bound)
          ++ b.freeVars (v :: bound) = []
      rw [isLitE_freeVars n hn bound, ih hb (v :: bound), hc, hq]
      simp [GPred.freeVars, parTable_freeVars]

/-- `ground` refines the language's own scoping predicate. -/
theorem ground_wellScoped (c : Circ) (h : ground c = true) : c.wellScoped [] [] = true := by
  simp [Circ.wellScoped, ground_freeVars c h [], ground_arrSyms c h]

/-- **★★★ A ground circuit's bit-value action does not depend on the variable environment.**

Eighteen arms; the only content is that each index expression is a literal (§1) and that the
structural arms propagate the hypothesis.  The five arms `applyNat` sends to the identity
(`H`, `Rz`, `measure`, `cif`, `prim`, `call`, `inv`) need no hypothesis at all. -/
theorem applyNat_env_congr : ∀ (c : Circ), ground c = true →
    ∀ (env env' : VarEnv) (f : Nat → Bool),
      Circ.applyNat env c f = Circ.applyNat env' c f := by
  intro c
  induction c with
  | skip => intro _ _ _ _; rfl
  | H q => intro _ _ _ _; rfl
  | Rz q k => intro _ _ _ _; rfl
  | measure q c => intro _ _ _ _; rfl
  | cif c b _ => intro _ _ _ _; rfl
  | prim n args => intro _ _ _ _; rfl
  | call n args => intro _ _ _ _; rfl
  | X q =>
      intro h env env' f
      show setBit f (q.eval env) (!(f (q.eval env))) = setBit f (q.eval env') (!(f (q.eval env')))
      rw [isLitE_eval q h env env' [] []]
  | CX a b =>
      intro h env env' f
      simp only [ground, Bool.and_eq_true] at h
      show setBit f (b.eval env) (xor (f (b.eval env)) (f (a.eval env))) = _
      rw [isLitE_eval a h.1 env env' [] [], isLitE_eval b h.2 env env' [] []]
      rfl
  | CCX a b c =>
      intro h env env' f
      simp only [ground, Bool.and_eq_true] at h
      show setBit f (c.eval env) (xor (f (c.eval env)) (f (a.eval env) && f (b.eval env))) = _
      rw [isLitE_eval a h.1.1 env env' [] [], isLitE_eval b h.1.2 env env' [] [],
        isLitE_eval c h.2 env env' [] []]
      rfl
  | ctrl q b ih =>
      intro h env env' f
      simp only [ground, Bool.and_eq_true] at h
      show (if f (q.eval env) then Circ.applyNat env b f else f) = _
      rw [isLitE_eval q h.1 env env' [] [], ih h.2 env env' f]
      rfl
  | embed o b ih =>
      intro h env env' f
      simp only [ground, Bool.and_eq_true] at h
      show (fun i => if o.eval env ≤ i
              then Circ.applyNat env b (fun j => f (j + o.eval env)) (i - o.eval env)
              else f i) = _
      rw [isLitE_eval o h.1 env env' [] [], ih h.2 env env' _]
      rfl
  | seq a b iha ihb =>
      intro h env env' f
      simp only [ground, Bool.and_eq_true] at h
      show Circ.applyNat env b (Circ.applyNat env a f) = _
      rw [iha h.1 env env' f, ihb h.2 env env' _]
      rfl
  | ite p a b _ _ => intro h; simp [ground] at h
  | forRange v lo hi b _ => intro h; simp [ground] at h
  | forRangeH v lo hi b _ => intro h; simp [ground] at h
  | forRangeDown v hi b _ => intro h; simp [ground] at h
  | cifPar _ _ _ _ _ _ => intro _ _ _ _; rfl

/-! ## §3. `instantiate` lands in the ground fragment -/

/-- `reverse` preserves groundness: on a ground circuit it only permutes `seq` and descends
    through `cif`/`ctrl`/`embed`, and the arms that would reintroduce a variable
    (`forRange`'s mirrored `substE`) cannot occur. -/
theorem ground_reverse : ∀ (c : Circ), ground c = true → ground (Circ.reverse c) = true := by
  intro c
  induction c with
  | skip => intro h; exact h
  | X q => intro h; exact h
  | H q => intro h; exact h
  | CX a b => intro h; exact h
  | Rz a b => intro h; exact h
  | measure a b => intro h; exact h
  | CCX a b c => intro h; exact h
  | prim n args => intro h; exact h
  | cif c b ih =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show (isLitE c && ground (Circ.reverse b)) = true
      simp only [Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩
  | ctrl c b ih =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show (isLitE c && ground (Circ.reverse b)) = true
      simp only [Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩
  | embed c b ih =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show (isLitE c && ground (Circ.reverse b)) = true
      simp only [Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩
  | seq a b iha ihb =>
      intro h
      simp only [ground, Bool.and_eq_true] at h
      show (ground (Circ.reverse b) && ground (Circ.reverse a)) = true
      simp only [Bool.and_eq_true]
      exact ⟨ihb h.2, iha h.1⟩
  | call n args => intro h; simp [ground] at h
  | ite p a b _ _ => intro h; simp [ground] at h
  | forRange v lo hi b _ => intro h; simp [ground] at h
  | forRangeH v lo hi b _ => intro h; simp [ground] at h
  | forRangeDown v hi b _ => intro h; simp [ground] at h
  | cifPar v n c q b ih =>
      intro h
      have hk := (ground_cifPar_parts h).2.2.2.1
      have hpb : Circ.parBody b = true := by
        simp only [FormalRV.QParam.parKeeps, Bool.and_eq_true] at hk; exact hk.1
      show ground (Circ.cifPar v n c q (Circ.reverse b)) = true
      rw [FormalRV.QParam.parLeaf_reverse b hpb]
      exact h

/-- The accumulate-shaped loop unrolling stays ground. -/
private theorem ground_foldl_seq (g : Nat → Circ) (hg : ∀ k, ground (g k) = true) :
    ∀ (ks : List Nat) (init : Circ), ground init = true →
      ground (ks.foldl (fun acc k => Circ.seq acc (g k)) init) = true := by
  intro ks
  induction ks with
  | nil => intro init h; exact h
  | cons k rest ih =>
      intro init h
      exact ih (Circ.seq init (g k)) (by simp only [ground, Bool.and_eq_true]; exact ⟨h, hg k⟩)

/-- The head-first loop unrolling stays ground. -/
private theorem ground_foldr_seq (g : Nat → Circ) (hg : ∀ k, ground (g k) = true) :
    ∀ (ks : List Nat) (init : Circ), ground init = true →
      ground (ks.foldr (fun k acc => Circ.seq (g k) acc) init) = true := by
  intro ks
  induction ks with
  | nil => intro init h; exact h
  | cons k rest ih =>
      intro init h
      show ground (Circ.seq (g k) (rest.foldr (fun k acc => Circ.seq (g k) acc) init)) = true
      simp only [ground, Bool.and_eq_true]
      exact ⟨hg k, ih init h⟩

private theorem all_isLitE_map_lit (env : VarEnv) (aenv : ArrEnv) :
    ∀ (args : List GExpr), (args.map (fun e => GExpr.lit (e.eval env aenv))).all isLitE = true := by
  intro args
  induction args with
  | nil => rfl
  | cons x xs ih => simp [List.all_cons, isLitE, ih]

/-- **★★★ `instantiate` produces a ground circuit**, given enough fuel and no un-inlinable call.

`hasCall = false` is the honest hypothesis: `instantiate`'s `.call` arm returns the call UNCHANGED
when the gadget is missing from `genv`, and a surviving `.call` carries its original (possibly
table-reading) arguments.  `depth c < fuel` is the fuel-sufficiency side: at `fuel = 0`
`instantiate` is the identity, which is not ground for any interesting `c`. -/
theorem ground_instantiate (genv : GadgetEnv) (aenv : ArrEnv) :
    ∀ (fuel : Nat) (c : Circ), c.hasCall = false → depth c < fuel →
      ∀ (env : VarEnv), ground (Circ.instantiate genv aenv fuel env c) = true := by
  intro fuel
  induction fuel with
  | zero => intro c _ hd _; exact absurd hd (Nat.not_lt_zero _)
  | succ n ih =>
      intro c hcall hd env
      cases c with
      | skip => rfl
      | X q => rfl
      | H q => rfl
      | CX a b => rfl
      | Rz a b => rfl
      | measure a b => rfl
      | CCX a b c => rfl
      | prim m args =>
          show (args.map (fun e => GExpr.lit (e.eval env aenv))).all isLitE = true
          exact all_isLitE_map_lit env aenv args
      | call m args => simp [Circ.hasCall] at hcall
      | cif c b =>
          have hd' : depth b < n := Nat.lt_of_succ_lt_succ hd
          show (isLitE (GExpr.lit (c.eval env aenv)) &&
            ground (Circ.instantiate genv aenv n env b)) = true
          simp only [isLitE, Bool.true_and]
          exact ih b hcall hd' env
      | ctrl c b =>
          have hd' : depth b < n := Nat.lt_of_succ_lt_succ hd
          show (isLitE (GExpr.lit (c.eval env aenv)) &&
            ground (Circ.instantiate genv aenv n env b)) = true
          simp only [isLitE, Bool.true_and]
          exact ih b hcall hd' env
      | embed c b =>
          have hd' : depth b < n := Nat.lt_of_succ_lt_succ hd
          show (isLitE (GExpr.lit (c.eval env aenv)) &&
            ground (Circ.instantiate genv aenv n env b)) = true
          simp only [isLitE, Bool.true_and]
          exact ih b hcall hd' env
      | seq a b =>
          simp only [Circ.hasCall, Bool.or_eq_false_iff] at hcall
          have hda : depth a < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_lt_succ hd)
          have hdb : depth b < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_succ_lt_succ hd)
          show (ground (Circ.instantiate genv aenv n env a) &&
            ground (Circ.instantiate genv aenv n env b)) = true
          rw [ih a hcall.1 hda env, ih b hcall.2 hdb env]
          rfl
      | ite p a b =>
          simp only [Circ.hasCall, Bool.or_eq_false_iff] at hcall
          have hda : depth a < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_lt_succ hd)
          have hdb : depth b < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_succ_lt_succ hd)
          show ground (if p.eval env aenv then Circ.instantiate genv aenv n env a
                       else Circ.instantiate genv aenv n env b) = true
          by_cases hp : p.eval env aenv = true
          · rw [if_pos hp]; exact ih a hcall.1 hda env
          · rw [if_neg hp]; exact ih b hcall.2 hdb env
      | forRange v lo hi b =>
          have hd' : depth b < n := Nat.lt_of_succ_lt_succ hd
          show ground ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
            (fun acc k => Circ.seq acc
              (Circ.instantiate genv aenv n ((v, lo.eval env aenv + k) :: env) b)) Circ.skip) = true
          exact ground_foldl_seq _ (fun k => ih b hcall hd' _) _ Circ.skip rfl
      | forRangeH v lo hi b =>
          have hd' : depth b < n := Nat.lt_of_succ_lt_succ hd
          show ground ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
            (fun k acc => Circ.seq
              (Circ.instantiate genv aenv n ((v, lo.eval env aenv + k) :: env) b) acc)
            Circ.skip) = true
          exact ground_foldr_seq _ (fun k => ih b hcall hd' _) _ Circ.skip rfl
      | forRangeDown v hi b =>
          have hd' : depth b < n := Nat.lt_of_succ_lt_succ hd
          show ground (((List.range (hi.eval env aenv)).reverse).foldl
            (fun acc k => Circ.seq acc
              (Circ.instantiate genv aenv n ((v, k) :: env) b)) Circ.skip) = true
          exact ground_foldl_seq _ (fun k => ih b hcall hd' _) _ Circ.skip rfl
      | cifPar v n0 c q b =>
          have hd' : depth b < n := Nat.lt_of_succ_lt_succ hd
          show ground (if Circ.parBody b && !((Circ.freeVars [] b).contains v) then _ else _) = true
          split
          · rename_i hkp
            exact ground_parNode v _ (fun k => c.eval ((v, k) :: env) aenv)
              (fun k => q.eval ((v, k) :: env) aenv) _
              (FormalRV.QParam.parKeeps_elab genv aenv v n env b hkp) (ih b hcall hd' env)
          refine ground_foldl_seq (fun k => if q.eval ((v, k) :: env) aenv
              then Circ.cif (.lit (c.eval ((v, k) :: env) aenv))
                     (Circ.instantiate genv aenv n ((v, k) :: env) b)
              else Circ.skip) (fun k => ?_) _ Circ.skip rfl
          (try dsimp only)
          split
          · show (isLitE (GExpr.lit _) && ground (Circ.instantiate genv aenv n _ b)) = true
            simp only [isLitE, Bool.true_and]
            exact ih b hcall hd' _
          · rfl

/-! ## §4. ★★★ THE BRIDGE -/

/-- On a ground circuit, `applyNatDefined`'s array conjunct is free. -/
theorem ground_applyNatDefined (c : Circ) (hg : ground c = true)
    (hb : c.basisDefined = true) (hc : c.classicalFree = true) : c.applyNatDefined = true := by
  simp [Circ.applyNatDefined, hb, hc, ground_arrSyms c hg]

/-- **★★★★★ THE BRIDGE.  On an instantiated circuit the bit-value rail and the `denote` rail
agree, at EVERY variable environment and EVERY array environment.**

This is the licence the value layer was missing.  Before instantiation `Circ.applyNat` reads every
table as zero and is not a faithful semantics of a table-driven gadget; after instantiation there
is no table left to read, and this says so.  `env'` is universally quantified independently of
`env`, which is the formal content of "the emitted circuit no longer consults an environment". -/
theorem ground_denote_eq_applyNat (c : Circ) (hg : ground c = true)
    (hb : c.basisDefined = true) (hc : c.classicalFree = true)
    (env env' : VarEnv) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv c s = (Circ.applyNat env' c s.1, s.2) := by
  rw [ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined c
        (ground_applyNatDefined c hg hb hc) env aenv s,
    applyNat_env_congr c hg env env' s.1]

/-- The composite: `instantiate` then read on the bit-value rail is `denote` of the instantiated
circuit, at any environments. -/
theorem instantiate_denote_eq_applyNat (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (c : Circ)
    (hcall : c.hasCall = false) (hd : depth c < fuel) (env : VarEnv)
    (hb : (Circ.instantiate genv aenv fuel env c).basisDefined = true)
    (hc : (Circ.instantiate genv aenv fuel env c).classicalFree = true)
    (env₁ env₂ : VarEnv) (aenv' : ArrEnv) (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env₁ aenv' (Circ.instantiate genv aenv fuel env c) s
      = (Circ.applyNat env₂ (Circ.instantiate genv aenv fuel env c) s.1, s.2) :=
  ground_denote_eq_applyNat _ (ground_instantiate genv aenv fuel c hcall hd env) hb hc env₁ env₂
    aenv' s

/-! ## §5. Loop unrolling on the bit-value rail

`instantiate` turns a `forRange` into a left-nested `seq` chain built by `List.foldl`.  These two
lemmas say `applyNat` transports that chain to the corresponding state fold — the bit-value
counterpart of `BaseComFold.c_eval_foldl_useq`. -/

/-- **`applyNat` of an accumulate-shaped chain is the state `foldl`.** -/
theorem applyNat_foldl_seq (env : VarEnv) (g : Nat → Circ) :
    ∀ (ks : List Nat) (init : Circ) (f : Nat → Bool),
      Circ.applyNat env (ks.foldl (fun acc k => Circ.seq acc (g k)) init) f
        = ks.foldl (fun st k => Circ.applyNat env (g k) st) (Circ.applyNat env init f) := by
  intro ks
  induction ks with
  | nil => intro init f; rfl
  | cons k rest ih =>
      intro init f
      show Circ.applyNat env
          (rest.foldl (fun acc k => Circ.seq acc (g k)) (Circ.seq init (g k))) f = _
      rw [ih (Circ.seq init (g k)) f]
      rfl

/-- The same with the `skip` seed `instantiate` actually emits. -/
theorem applyNat_foldl_seq_skip (env : VarEnv) (g : Nat → Circ) (ks : List Nat) (f : Nat → Bool) :
    Circ.applyNat env (ks.foldl (fun acc k => Circ.seq acc (g k)) Circ.skip) f
      = ks.foldl (fun st k => Circ.applyNat env (g k) st) f :=
  applyNat_foldl_seq env g ks Circ.skip f

/-- **`applyNat` of a head-first chain is the same state `foldl`** — the two loop shapes are
extensionally equal on bit values, which is what `forRangeH`'s docstring asserts. -/
theorem applyNat_foldr_seq (env : VarEnv) (g : Nat → Circ) :
    ∀ (ks : List Nat) (init : Circ) (f : Nat → Bool),
      Circ.applyNat env (ks.foldr (fun k acc => Circ.seq (g k) acc) init) f
        = Circ.applyNat env init (ks.foldl (fun st k => Circ.applyNat env (g k) st) f) := by
  intro ks
  induction ks with
  | nil => intro init f; rfl
  | cons k rest ih =>
      intro init f
      show Circ.applyNat env (rest.foldr (fun k acc => Circ.seq (g k) acc) init)
          (Circ.applyNat env (g k) f) = _
      rw [ih init (Circ.applyNat env (g k) f)]
      rfl

/-- `foldl` respects a pointwise-equal step function.  (`ArrEnvIrrelevance` has this too, but
`private`; stated here so the unrolling lemmas below are usable outside that file.) -/
theorem foldl_congr_fn {A B : Type} (g g' : A → B → A) (h : ∀ a b, g a b = g' a b) :
    ∀ (l : List B) (a : A), l.foldl g a = l.foldl g' a := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x xs ih => intro a; show xs.foldl g (g a x) = xs.foldl g' (g' a x); rw [h a x, ih]

/-! ### The unrolling equations

`instantiate`'s own defining equations, exposed as rewrite rules so a value proof never has to
`show` a fully unrolled term.  All four are `rfl`; their value is that they name the shape. -/

theorem instantiate_forRange (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (v : String)
    (lo hi : GExpr) (b : Circ) (env : VarEnv) :
    Circ.instantiate genv aenv (fuel + 1) env (.forRange v lo hi b)
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => Circ.seq acc
            (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b)) Circ.skip := rfl

theorem instantiate_forRangeDown (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (v : String)
    (hi : GExpr) (b : Circ) (env : VarEnv) :
    Circ.instantiate genv aenv (fuel + 1) env (.forRangeDown v hi b)
      = ((List.range (hi.eval env aenv)).reverse).foldl
          (fun acc k => Circ.seq acc
            (Circ.instantiate genv aenv fuel ((v, k) :: env) b)) Circ.skip := rfl

theorem instantiate_forRangeH (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (v : String)
    (lo hi : GExpr) (b : Circ) (env : VarEnv) :
    Circ.instantiate genv aenv (fuel + 1) env (.forRangeH v lo hi b)
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
          (fun k acc => Circ.seq
            (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b) acc)
          Circ.skip := rfl

/-- `denote` of an accumulate-shaped chain is the state `foldl` — the `denote` twin of
`applyNat_foldl_seq`. -/
theorem denote_foldl_seq (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) :
    ∀ (ks : List Nat) (init : Circ) (s : (Nat → Bool) × (Nat → Bool)),
      Circ.denote env aenv (ks.foldl (fun acc k => Circ.seq acc (g k)) init) s
        = ks.foldl (fun st k => Circ.denote env aenv (g k) st) (Circ.denote env aenv init s) := by
  intro ks
  induction ks with
  | nil => intro init s; rfl
  | cons k rest ih =>
      intro init s
      show Circ.denote env aenv
          (rest.foldl (fun acc k => Circ.seq acc (g k)) (Circ.seq init (g k))) s = _
      rw [ih (Circ.seq init (g k)) s]
      rfl

/-- …and of a head-first chain. -/
theorem denote_foldr_seq (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) :
    ∀ (ks : List Nat) (init : Circ) (s : (Nat → Bool) × (Nat → Bool)),
      Circ.denote env aenv (ks.foldr (fun k acc => Circ.seq (g k) acc) init) s
        = Circ.denote env aenv init
            (ks.foldl (fun st k => Circ.denote env aenv (g k) st) s) := by
  intro ks
  induction ks with
  | nil => intro init s; rfl
  | cons k rest ih =>
      intro init s
      show Circ.denote env aenv (rest.foldr (fun k acc => Circ.seq (g k) acc) init)
          (Circ.denote env aenv (g k) s) = _
      rw [ih init (Circ.denote env aenv (g k) s)]
      rfl

theorem instantiate_ite (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (p : GPred) (x y : Circ)
    (env : VarEnv) :
    Circ.instantiate genv aenv (fuel + 1) env (.ite p x y)
      = if p.eval env aenv then Circ.instantiate genv aenv fuel env x
        else Circ.instantiate genv aenv fuel env y := rfl

theorem instantiate_CX (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (a b : GExpr)
    (env : VarEnv) :
    Circ.instantiate genv aenv (fuel + 1) env (.CX a b)
      = Circ.CX (.lit (a.eval env aenv)) (.lit (b.eval env aenv)) := rfl

/-- **★★ `applyNat` of an instantiated `forRange` is the state fold over its range.**  This is the
lemma a value proof about a frozen loop actually applies: it eliminates BOTH the unrolling and the
`seq` chain in one step. -/
theorem applyNat_instantiate_forRange (genv : GadgetEnv) (aenv : ArrEnv) (E : VarEnv) (fuel : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (env : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate genv aenv (fuel + 1) env (.forRange v lo hi b)) f
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun st k => Circ.applyNat E
            (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b) st) f := by
  rw [instantiate_forRange]
  exact applyNat_foldl_seq_skip E _ _ f

/-- The descending companion. -/
theorem applyNat_instantiate_forRangeDown (genv : GadgetEnv) (aenv : ArrEnv) (E : VarEnv)
    (fuel : Nat) (v : String) (hi : GExpr) (b : Circ) (env : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate genv aenv (fuel + 1) env (.forRangeDown v hi b)) f
      = ((List.range (hi.eval env aenv)).reverse).foldl
          (fun st k => Circ.applyNat E
            (Circ.instantiate genv aenv fuel ((v, k) :: env) b) st) f := by
  rw [instantiate_forRangeDown]
  exact applyNat_foldl_seq_skip E _ _ f

/-- **★★ The compile-time branch really is resolved at the SUPPLIED `aenv`.**  This is the step
that repairs the defect in the module header: `p.eval env aenv` on the right consults the real
array environment, whereas `applyNat` on the un-instantiated `ite` would have consulted `[]`. -/
theorem applyNat_instantiate_ite (genv : GadgetEnv) (aenv : ArrEnv) (E : VarEnv) (fuel : Nat)
    (p : GPred) (x y : Circ) (env : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate genv aenv (fuel + 1) env (.ite p x y)) f
      = if p.eval env aenv then Circ.applyNat E (Circ.instantiate genv aenv fuel env x) f
        else Circ.applyNat E (Circ.instantiate genv aenv fuel env y) f := by
  rw [instantiate_ite]
  by_cases h : p.eval env aenv = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem applyNat_instantiate_skip (genv : GadgetEnv) (aenv : ArrEnv) (E : VarEnv) (fuel : Nat)
    (env : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate genv aenv (fuel + 1) env Circ.skip) f = f := rfl

/-- `applyNat` of an instantiated `CX`: the target is XORed with the control, at wires resolved
against the supplied environments. -/
theorem applyNat_instantiate_CX (genv : GadgetEnv) (aenv : ArrEnv) (E : VarEnv) (fuel : Nat)
    (a b : GExpr) (env : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate genv aenv (fuel + 1) env (.CX a b)) f
      = setBit f (b.eval env aenv) (xor (f (b.eval env aenv)) (f (a.eval env aenv))) := rfl

/-- **`substE` PRESERVES DEPTH.**  It rewrites index expressions and never changes a constructor, so
the fuel a body needs is the fuel its substituted instance needs.  Every call-site bridge needs this:
`instantiate`'s `.call` arm hands on `d.body.substE σ`, and the fuel side condition is stated on the
body. -/
theorem depth_substE : ∀ (c : Circ) (σ : List (String × GExpr)), depth (c.substE σ) = depth c := by
  intro c
  induction c with
  | skip => intro _; rfl
  | X q => intro _; rfl
  | H q => intro _; rfl
  | CX a b => intro _; rfl
  | Rz a b => intro _; rfl
  | measure a b => intro _; rfl
  | CCX a b c => intro _; rfl
  | prim n args => intro _; rfl
  | call n args => intro _; rfl
  | cif c b ih => intro σ; show depth (b.substE σ) + 1 = depth b + 1; rw [ih]
  | ctrl c b ih => intro σ; show depth (b.substE σ) + 1 = depth b + 1; rw [ih]
  | embed c b ih => intro σ; show depth (b.substE σ) + 1 = depth b + 1; rw [ih]
  | seq a b iha ihb =>
      intro σ
      show max (depth (a.substE σ)) (depth (b.substE σ)) + 1 = max (depth a) (depth b) + 1
      rw [iha, ihb]
  | ite p a b iha ihb =>
      intro σ
      show max (depth (a.substE σ)) (depth (b.substE σ)) + 1 = max (depth a) (depth b) + 1
      rw [iha, ihb]
  | forRange v lo hi b ih =>
      intro σ; show depth (b.substE _) + 1 = depth b + 1; rw [ih]
  | forRangeH v lo hi b ih =>
      intro σ; show depth (b.substE _) + 1 = depth b + 1; rw [ih]
  | forRangeDown v hi b ih =>
      intro σ; show depth (b.substE _) + 1 = depth b + 1; rw [ih]
  | cifPar v n c q b ih =>
      intro σ; show depth (b.substE _) + 1 = depth b + 1; rw [ih]

/-! ## §5b. ★★★★★ `instantiate` PRESERVES `applyNat` — on the fragment where it may

The complement of §4.  §4 says the bit-value rail becomes *readable* after instantiation; this says
that on the fragment `applyNat` already understood, instantiation *changes nothing*.  The two
together are what lets a gadget's pre-existing `applyNat` value theorem be quoted about the
INSTANTIATED program without re-proving it.

⚠ The hypotheses are exactly the failure modes, and each is exhibited in §6:
* `arrSyms c = []` — a table-reading `ite` genuinely changes meaning (that is the whole subject of
  this module), so the cascade is OUTSIDE this lemma.  `instantiate_changes_meaning_on_a_table_read`.
* `basisDefined c = true` — rules out `.call` (`applyNat` sends it to the identity while
  `instantiate` inlines it), `.inv`, `.prim` and `.H`.
* `depth c < fuel` — needed only in the loop arms, where the binder is pushed onto the environment
  `instantiate` uses but not onto the one `applyNat` reads. -/

/-- A basis-defined circuit contains no `call`. -/
theorem basisDefined_hasCall : ∀ (c : Circ), c.basisDefined = true → c.hasCall = false := by
  intro c
  induction c with
  | skip => intro _; rfl
  | X q => intro _; rfl
  | H q => intro h; simp [Circ.basisDefined] at h
  | CX a b => intro _; rfl
  | Rz a b => intro _; rfl
  | measure a b => intro _; rfl
  | CCX a b c => intro _; rfl
  | prim n args => intro h; simp [Circ.basisDefined] at h
  | call n args => intro h; simp [Circ.basisDefined] at h
  | cif c b ih => intro h; exact ih h
  | ctrl c b ih => intro h; exact ih h
  | embed c b ih => intro h; exact ih h
  | ite p a b iha ihb =>
      intro h
      simp only [Circ.basisDefined, Bool.and_eq_true] at h
      show (a.hasCall || b.hasCall) = false
      rw [iha h.1, ihb h.2]; rfl
  | seq a b iha ihb =>
      intro h
      simp only [Circ.basisDefined, Bool.and_eq_true] at h
      show (a.hasCall || b.hasCall) = false
      rw [iha h.1, ihb h.2]; rfl
  | forRange v lo hi b ih => intro h; exact ih h
  | forRangeH v lo hi b ih => intro h; exact ih h
  | forRangeDown v hi b ih => intro h; exact ih h
  | cifPar _ _ _ _ b ih => intro h; exact ih h

/-- **★★★★★ INSTANTIATION IS `applyNat`-INVARIANT on the basis-defined, array-free fragment.**

So a value theorem already stated on a gadget's parametric body — `ppBody_value`, every `cxCascade`
result — transports to the instantiated program for free.  Without this, every such theorem is
stranded on the un-instantiated side of the seam. -/
theorem applyNat_instantiate_eq (genv : GadgetEnv) (aenv : ArrEnv) :
    ∀ (fuel : Nat) (c : Circ), c.basisDefined = true → c.arrSyms = [] → depth c < fuel →
      ∀ (env : VarEnv) (f : Nat → Bool),
        Circ.applyNat env (Circ.instantiate genv aenv fuel env c) f = Circ.applyNat env c f := by
  intro fuel
  induction fuel with
  | zero => intro c _ _ hd; exact absurd hd (Nat.not_lt_zero _)
  | succ n ih =>
      intro c hb ha hd env f
      cases c with
      | skip => rfl
      | H q => simp [Circ.basisDefined] at hb
      | prim m args => simp [Circ.basisDefined] at hb
      | call m args => simp [Circ.basisDefined] at hb
      | Rz a b => rfl
      | measure a b => rfl
      | cif c b => rfl
      | cifPar v n0 c q b =>
          show Circ.applyNat env
            (if Circ.parBody b && !((Circ.freeVars [] b).contains v) then _ else _) f = f
          split
          · rfl
          show Circ.applyNat env ((List.range (n0.eval env aenv)).foldl
              (fun acc k => Circ.seq acc (if q.eval ((v, k) :: env) aenv
                 then Circ.cif (.lit (c.eval ((v, k) :: env) aenv))
                        (Circ.instantiate genv aenv n ((v, k) :: env) b)
                 else Circ.skip)) Circ.skip) f = f
          rw [applyNat_foldl_seq_skip]
          suffices key : ∀ (l : List Nat) (g : Nat → Bool),
              l.foldl (fun st k => Circ.applyNat env (if q.eval ((v, k) :: env) aenv
                then Circ.cif (.lit (c.eval ((v, k) :: env) aenv))
                       (Circ.instantiate genv aenv n ((v, k) :: env) b)
                else Circ.skip) st) g = g from key _ f
          intro l
          induction l with
          | nil => intro g; rfl
          | cons k ks ihl =>
              intro g
              rw [List.foldl_cons]
              have hcell : Circ.applyNat env (if q.eval ((v, k) :: env) aenv
                  then Circ.cif (.lit (c.eval ((v, k) :: env) aenv))
                         (Circ.instantiate genv aenv n ((v, k) :: env) b)
                  else Circ.skip) g = g := by split <;> rfl
              rw [hcell]; exact ihl g
      | X q =>
          show setBit f (q.eval env aenv) (!(f (q.eval env aenv)))
            = setBit f (q.eval env []) (!(f (q.eval env [])))
          rw [ArrEnvIrrelevance.gexpr_eval_congr q ha env aenv []]
      | CX a b =>
          simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
          show setBit f (b.eval env aenv) (xor (f (b.eval env aenv)) (f (a.eval env aenv))) = _
          rw [ArrEnvIrrelevance.gexpr_eval_congr a ha.1 env aenv [],
            ArrEnvIrrelevance.gexpr_eval_congr b ha.2 env aenv []]
          rfl
      | CCX a b c =>
          simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
          show setBit f (c.eval env aenv)
            (xor (f (c.eval env aenv)) (f (a.eval env aenv) && f (b.eval env aenv))) = _
          rw [ArrEnvIrrelevance.gexpr_eval_congr a ha.1.1 env aenv [],
            ArrEnvIrrelevance.gexpr_eval_congr b ha.1.2 env aenv [],
            ArrEnvIrrelevance.gexpr_eval_congr c ha.2 env aenv []]
          rfl
      | ctrl q b =>
          simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
          show (if f (q.eval env aenv) then
                  Circ.applyNat env (Circ.instantiate genv aenv n env b) f else f) = _
          rw [ArrEnvIrrelevance.gexpr_eval_congr q ha.1 env aenv [],
            ih b hb ha.2 (Nat.lt_of_succ_lt_succ hd) env f]
          rfl
      | embed o b =>
          simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
          show (fun i => if o.eval env aenv ≤ i
                  then Circ.applyNat env (Circ.instantiate genv aenv n env b)
                    (fun j => f (j + o.eval env aenv)) (i - o.eval env aenv)
                  else f i) = _
          rw [ArrEnvIrrelevance.gexpr_eval_congr o ha.1 env aenv [],
            ih b hb ha.2 (Nat.lt_of_succ_lt_succ hd) env _]
          rfl
      | seq a b =>
          simp only [Circ.basisDefined, Bool.and_eq_true] at hb
          simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
          have hda : depth a < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_lt_succ hd)
          have hdb : depth b < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_succ_lt_succ hd)
          show Circ.applyNat env (Circ.instantiate genv aenv n env b)
            (Circ.applyNat env (Circ.instantiate genv aenv n env a) f) = _
          rw [ih a hb.1 ha.1 hda env f, ih b hb.2 ha.2 hdb env _]
          rfl
      | ite p x y =>
          simp only [Circ.basisDefined, Bool.and_eq_true] at hb
          simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
          have hdx : depth x < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_lt_succ hd)
          have hdy : depth y < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_succ_lt_succ hd)
          show Circ.applyNat env (if p.eval env aenv then Circ.instantiate genv aenv n env x
                 else Circ.instantiate genv aenv n env y) f
            = (if p.eval env [] then Circ.applyNat env x f else Circ.applyNat env y f)
          rw [ArrEnvIrrelevance.gpred_eval_congr p ha.1.1 env aenv []]
          by_cases hp : p.eval env [] = true
          · rw [if_pos hp, if_pos hp]; exact ih x hb.1 ha.1.2 hdx env f
          · rw [if_neg hp, if_neg hp]; exact ih y hb.2 ha.2 hdy env f
      | forRange v lo hi b =>
          simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
          have hdb : depth b < n := Nat.lt_of_succ_lt_succ hd
          rw [applyNat_instantiate_forRange]
          show _ = (List.range (hi.eval env [] - lo.eval env [])).foldl
            (fun acc k => Circ.applyNat ((v, lo.eval env [] + k) :: env) b acc) f
          rw [ArrEnvIrrelevance.gexpr_eval_congr lo ha.1.1 env aenv [],
            ArrEnvIrrelevance.gexpr_eval_congr hi ha.1.2 env aenv []]
          refine foldl_congr_fn _ _ (fun st k => ?_) _ f
          rw [applyNat_env_congr _
            (ground_instantiate genv aenv n b (basisDefined_hasCall b hb) hdb _) env _ st]
          exact ih b hb ha.2 hdb _ st
      | forRangeH v lo hi b =>
          simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
          have hdb : depth b < n := Nat.lt_of_succ_lt_succ hd
          show Circ.applyNat env ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
              (fun k acc => Circ.seq
                (Circ.instantiate genv aenv n ((v, lo.eval env aenv + k) :: env) b) acc)
              Circ.skip) f
            = (List.range (hi.eval env [] - lo.eval env [])).foldl
              (fun acc k => Circ.applyNat ((v, lo.eval env [] + k) :: env) b acc) f
          rw [applyNat_foldr_seq env _ _ Circ.skip f,
            ArrEnvIrrelevance.gexpr_eval_congr lo ha.1.1 env aenv [],
            ArrEnvIrrelevance.gexpr_eval_congr hi ha.1.2 env aenv []]
          show (List.range (hi.eval env [] - lo.eval env [])).foldl
              (fun st k => Circ.applyNat env
                (Circ.instantiate genv aenv n ((v, lo.eval env [] + k) :: env) b) st) f = _
          refine foldl_congr_fn _ _ (fun st k => ?_) _ f
          rw [applyNat_env_congr _
            (ground_instantiate genv aenv n b (basisDefined_hasCall b hb) hdb _) env _ st]
          exact ih b hb ha.2 hdb _ st
      | forRangeDown v hi b =>
          simp only [Circ.arrSyms, List.append_eq_nil_iff] at ha
          have hdb : depth b < n := Nat.lt_of_succ_lt_succ hd
          rw [applyNat_instantiate_forRangeDown]
          show _ = ((List.range (hi.eval env [])).reverse).foldl
            (fun acc k => Circ.applyNat ((v, k) :: env) b acc) f
          rw [ArrEnvIrrelevance.gexpr_eval_congr hi ha.1 env aenv []]
          refine foldl_congr_fn _ _ (fun st k => ?_) _ f
          rw [applyNat_env_congr _
            (ground_instantiate genv aenv n b (basisDefined_hasCall b hb) hdb _) env _ st]
          exact ih b hb ha.2 hdb _ st

/-! ## §5c. ★★★★ THE INERT FRAGMENT — what `applyNat` cannot see at all

Generalises `Inline.applyNat_blind_to_mz`.  A measured release is `H ⨾ measure ⨾ cif …`, and all
three are the identity on bit values; so is anything built from them.  The point is that this
survives `instantiate`, which is what a frame argument about a released band needs. -/

/-- Circuits `Circ.applyNat` sends to the identity: no `X`/`CX`/`CCX` outside a `cif` body, and no
`call` — which `instantiate` would inline into something visible. -/
def inert : Circ → Bool
  | .skip | .H _ | .Rz _ _ | .measure _ _ | .cif _ _ | .prim _ _ | .cifPar _ _ _ _ _ => true
  | .call _ _ _ => false
  | .X _ | .CX _ _ | .CCX _ _ _ => false
  | .ctrl _ b | .embed _ b => inert b
  | .seq a b | .ite _ a b => inert a && inert b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => inert b

private theorem foldl_id {A : Type} (g : A → Nat → A) (h : ∀ x k, g x k = x) :
    ∀ (l : List Nat) (x : A), l.foldl g x = x := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons y ys ih => intro x; rw [List.foldl_cons, h x y]; exact ih x

/-- **An inert circuit is the identity on bit values, at every environment.** -/
theorem applyNat_inert : ∀ (c : Circ), inert c = true →
    ∀ (E : VarEnv) (f : Nat → Bool), Circ.applyNat E c f = f := by
  intro c
  induction c with
  | skip => intro _ _ _; rfl
  | H q => intro _ _ _; rfl
  | Rz q k => intro _ _ _; rfl
  | measure q c => intro _ _ _; rfl
  | cif c b _ => intro _ _ _; rfl
  | cifPar _ _ _ _ _ _ => intro _ _ _; rfl
  | prim n args => intro _ _ _; rfl
  | X q => intro h; simp only [inert] at h; exact absurd h (by simp)
  | CX a b => intro h; simp [inert] at h
  | CCX a b c => intro h; simp [inert] at h
  | call n args => intro h; simp [inert] at h
  | ctrl q b ih =>
      intro h E f
      show (if f (q.eval E) then Circ.applyNat E b f else f) = f
      rw [ih h E f]
      exact ite_self f
  | embed o b ih =>
      intro h E f
      show (fun i => if o.eval E ≤ i
              then Circ.applyNat E b (fun j => f (j + o.eval E)) (i - o.eval E) else f i) = f
      funext i
      rw [ih h E _]
      by_cases hi : o.eval E ≤ i
      · rw [if_pos hi]; congr 1; omega
      · rw [if_neg hi]
  | seq a b iha ihb =>
      intro h E f
      simp only [inert, Bool.and_eq_true] at h
      show Circ.applyNat E b (Circ.applyNat E a f) = f
      rw [iha h.1 E f, ihb h.2 E f]
  | ite p a b iha ihb =>
      intro h E f
      simp only [inert, Bool.and_eq_true] at h
      show (if p.eval E then Circ.applyNat E a f else Circ.applyNat E b f) = f
      rw [iha h.1 E f, ihb h.2 E f]
      exact ite_self f
  | forRange v lo hi b ih =>
      intro h E f
      show (List.range _).foldl (fun acc k => Circ.applyNat ((v, _ + k) :: E) b acc) f = f
      exact foldl_id _ (fun x k => ih h _ x) _ f
  | forRangeH v lo hi b ih =>
      intro h E f
      show (List.range _).foldl (fun acc k => Circ.applyNat ((v, _ + k) :: E) b acc) f = f
      exact foldl_id _ (fun x k => ih h _ x) _ f
  | forRangeDown v hi b ih =>
      intro h E f
      show ((List.range _).reverse).foldl (fun acc k => Circ.applyNat ((v, k) :: E) b acc) f = f
      exact foldl_id _ (fun x k => ih h _ x) _ f

private theorem inert_foldl_seq (g : Nat → Circ) (hg : ∀ k, inert (g k) = true) :
    ∀ (ks : List Nat) (init : Circ), inert init = true →
      inert (ks.foldl (fun acc k => Circ.seq acc (g k)) init) = true := by
  intro ks
  induction ks with
  | nil => intro init h; exact h
  | cons k rest ih =>
      intro init h
      exact ih (Circ.seq init (g k)) (by simp only [inert, Bool.and_eq_true]; exact ⟨h, hg k⟩)

private theorem inert_foldr_seq (g : Nat → Circ) (hg : ∀ k, inert (g k) = true) :
    ∀ (ks : List Nat) (init : Circ), inert init = true →
      inert (ks.foldr (fun k acc => Circ.seq (g k) acc) init) = true := by
  intro ks
  induction ks with
  | nil => intro init h; exact h
  | cons k rest ih =>
      intro init h
      show inert (Circ.seq (g k) (rest.foldr (fun k acc => Circ.seq (g k) acc) init)) = true
      simp only [inert, Bool.and_eq_true]
      exact ⟨hg k, ih init h⟩

/-- **Inertness survives instantiation.** -/
theorem inert_instantiate (genv : GadgetEnv) (aenv : ArrEnv) :
    ∀ (fuel : Nat) (c : Circ), inert c = true →
      ∀ (env : VarEnv), inert (Circ.instantiate genv aenv fuel env c) = true := by
  intro fuel
  induction fuel with
  | zero => intro c h _; exact h
  | succ n ih =>
      intro c h env
      cases c with
      | skip => rfl
      | H q => rfl
      | Rz a b => rfl
      | measure a b => rfl
      | prim m args => rfl
      | cif c b => rfl
      | X q => simp [inert] at h
      | CX a b => simp [inert] at h
      | CCX a b c => simp [inert] at h
      | call m args => simp [inert] at h
      | ctrl c b =>
          show (inert (Circ.instantiate genv aenv n env b)) = true
          exact ih b h env
      | embed c b =>
          show (inert (Circ.instantiate genv aenv n env b)) = true
          exact ih b h env
      | seq a b =>
          simp only [inert, Bool.and_eq_true] at h
          show (inert (Circ.instantiate genv aenv n env a) &&
            inert (Circ.instantiate genv aenv n env b)) = true
          rw [ih a h.1 env, ih b h.2 env]; rfl
      | ite p a b =>
          simp only [inert, Bool.and_eq_true] at h
          show inert (if p.eval env aenv then Circ.instantiate genv aenv n env a
                      else Circ.instantiate genv aenv n env b) = true
          by_cases hp : p.eval env aenv = true
          · rw [if_pos hp]; exact ih a h.1 env
          · rw [if_neg hp]; exact ih b h.2 env
      | forRange v lo hi b => exact inert_foldl_seq _ (fun k => ih b h _) _ Circ.skip rfl
      | forRangeH v lo hi b => exact inert_foldr_seq _ (fun k => ih b h _) _ Circ.skip rfl
      | forRangeDown v hi b => exact inert_foldl_seq _ (fun k => ih b h _) _ Circ.skip rfl
      | cifPar v n0 c q b =>
          show inert (if Circ.parBody b && !((Circ.freeVars [] b).contains v) then _ else _) = true
          split
          · rfl
          refine inert_foldl_seq (fun k => if q.eval ((v, k) :: env) aenv
              then Circ.cif (.lit (c.eval ((v, k) :: env) aenv))
                     (Circ.instantiate genv aenv n ((v, k) :: env) b)
              else Circ.skip) (fun k => ?_) _ Circ.skip rfl
          (try dsimp only)
          split <;> rfl

/-- **★★★★ AN INERT GADGET IS INVISIBLE ON THE BIT-VALUE RAIL, INSTANTIATED OR NOT.**

⚠ This is a statement about `applyNat`'s BLINDNESS, not about the gadget.  A measured release is
inert here and is emphatically not the identity physically; its real content lives on the density
rail. -/
theorem applyNat_instantiate_inert (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (c : Circ)
    (h : inert c = true) (env E : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate genv aenv fuel env c) f = f :=
  applyNat_inert _ (inert_instantiate genv aenv fuel c h env) E f

/-! ## §5d. ★★★★★★ THE `denote` RAIL — the 27 gadgets `applyNat` cannot see

`Inline.lean:892-905` measured that only 14 of Gidney-2025's 41 reachable gadgets are
`basisDefined`; the other 27 carry the paper's content and are measurement-bearing by construction.
`Circ.denote` is the two-register semantics that SEES `measure` and `cif`, so it is the rail those
27 need.  This section ports §5b to it.

★ **AND IT IS SIMPLER THERE, for a reason worth recording.**  `applyNat_instantiate_eq` needs
`arrSyms = []` because `Circ.applyNat` evaluates index expressions at the EMPTY `ArrEnv` while
`instantiate` uses the real one.  `Circ.denote` takes an `ArrEnv` and uses the SAME one
`instantiate` does — so the table-read hypothesis simply is not required here.  The `arrSyms`
side condition was an `applyNat` artifact, not a fact about instantiation. -/

/-- `Circ.noCall` (`GateLang.lean:533`) already means "no `call` AND no `inv`" — exactly the two
constructors `instantiate` treats differently from `denote`. -/
theorem hasCall_false_of_noCall : ∀ (c : Circ), c.noCall = true → c.hasCall = false := by
  intro c
  induction c with
  | skip => intro _; rfl
  | X q => intro _; rfl
  | H q => intro _; rfl
  | CX a b => intro _; rfl
  | Rz a b => intro _; rfl
  | measure a b => intro _; rfl
  | CCX a b c => intro _; rfl
  | prim n args => intro _; rfl
  | call n args => intro h; simp [Circ.noCall] at h
  | cif c b ih => intro h; exact ih h
  | ctrl c b ih => intro h; exact ih h
  | embed c b ih => intro h; exact ih h
  | ite p a b iha ihb =>
      intro h
      simp only [Circ.noCall, Bool.and_eq_true] at h
      show (a.hasCall || b.hasCall) = false
      rw [iha h.1, ihb h.2]; rfl
  | seq a b iha ihb =>
      intro h
      simp only [Circ.noCall, Bool.and_eq_true] at h
      show (a.hasCall || b.hasCall) = false
      rw [iha h.1, ihb h.2]; rfl
  | forRange v lo hi b ih => intro h; exact ih h
  | forRangeH v lo hi b ih => intro h; exact ih h
  | forRangeDown v hi b ih => intro h; exact ih h
  | cifPar _ _ _ _ b ih => intro h; exact ih h

/-- **★★★ A ground circuit's `denote` does not depend on the variable environment.**  The `denote`
twin of `applyNat_env_congr`; `ground` rules out every loop, so there are no binder arms. -/
theorem denote_env_congr : ∀ (c : Circ), ground c = true →
    ∀ (env env' : VarEnv) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool)),
      Circ.denote env aenv c s = Circ.denote env' aenv c s := by
  intro c
  induction c with
  | skip => intro _ _ _ _ _; rfl
  | H q => intro _ _ _ _ _; rfl
  | Rz q k => intro _ _ _ _ _; rfl
  | prim n args => intro _ _ _ _ _; rfl
  | call n args => intro _ _ _ _ _; rfl
  | X q =>
      intro h env env' aenv s
      show (fun j => if j = q.eval env aenv then !(s.1 (q.eval env aenv)) else s.1 j, s.2) = _
      rw [isLitE_eval q h env env' aenv aenv]
      rfl
  | CX a b =>
      intro h env env' aenv s
      simp only [ground, Bool.and_eq_true] at h
      show (fun j => if j = b.eval env aenv then xor (s.1 (b.eval env aenv)) (s.1 (a.eval env aenv))
              else s.1 j, s.2) = _
      rw [isLitE_eval a h.1 env env' aenv aenv, isLitE_eval b h.2 env env' aenv aenv]
      rfl
  | CCX a b c =>
      intro h env env' aenv s
      simp only [ground, Bool.and_eq_true] at h
      show (fun j => if j = c.eval env aenv
              then xor (s.1 (c.eval env aenv)) (s.1 (a.eval env aenv) && s.1 (b.eval env aenv))
              else s.1 j, s.2) = _
      rw [isLitE_eval a h.1.1 env env' aenv aenv, isLitE_eval b h.1.2 env env' aenv aenv,
        isLitE_eval c h.2 env env' aenv aenv]
      rfl
  | measure q c =>
      intro h env env' aenv s
      simp only [ground, Bool.and_eq_true] at h
      show (s.1, fun j => if j = c.eval env aenv then s.1 (q.eval env aenv) else s.2 j) = _
      rw [isLitE_eval q h.1 env env' aenv aenv, isLitE_eval c h.2 env env' aenv aenv]
      rfl
  | cif c b ih =>
      intro h env env' aenv s
      simp only [ground, Bool.and_eq_true] at h
      show (if s.2 (c.eval env aenv) then Circ.denote env aenv b s else s) = _
      rw [isLitE_eval c h.1 env env' aenv aenv, ih h.2 env env' aenv s]
      rfl
  | ctrl q b ih =>
      intro h env env' aenv s
      simp only [ground, Bool.and_eq_true] at h
      show (if s.1 (q.eval env aenv) then Circ.denote env aenv b s else s) = _
      rw [isLitE_eval q h.1 env env' aenv aenv, ih h.2 env env' aenv s]
      rfl
  | embed o b ih =>
      intro h env env' aenv s
      simp only [ground, Bool.and_eq_true] at h
      show (fun i => if o.eval env aenv ≤ i
              then (Circ.denote env aenv b (fun j => s.1 (j + o.eval env aenv), s.2)).1
                     (i - o.eval env aenv)
              else s.1 i,
            (Circ.denote env aenv b (fun j => s.1 (j + o.eval env aenv), s.2)).2) = _
      rw [isLitE_eval o h.1 env env' aenv aenv, ih h.2 env env' aenv _]
      rfl
  | seq a b iha ihb =>
      intro h env env' aenv s
      simp only [ground, Bool.and_eq_true] at h
      show Circ.denote env aenv b (Circ.denote env aenv a s) = _
      rw [iha h.1 env env' aenv s, ihb h.2 env env' aenv _]
      rfl
  | ite p a b _ _ => intro h; simp [ground] at h
  | forRange v lo hi b _ => intro h; simp [ground] at h
  | forRangeH v lo hi b _ => intro h; simp [ground] at h
  | forRangeDown v hi b _ => intro h; simp [ground] at h
  | cifPar v n c q b ih =>
      intro h env env' aenv s
      obtain ⟨hn, hc, hq, -, hb⟩ := ground_cifPar_parts h
      have hck : ∀ k : Nat, c.eval ((v, k) :: env) aenv = c.eval ((v, k) :: env') aenv := fun k ↦ by
        rw [hc, FormalRV.QParam.parTable_eval_env v _ 0 k env aenv,
          FormalRV.QParam.parTable_eval_env v _ 0 k env' aenv]
      have hqk : ∀ k : Nat, q.eval ((v, k) :: env) aenv = q.eval ((v, k) :: env') aenv := fun k ↦ by
        rw [hq]
        simp only [GPred.eval]
        rw [FormalRV.QParam.parTable_eval_env v _ 0 k env aenv,
          FormalRV.QParam.parTable_eval_env v _ 0 k env' aenv]
      have hbk : ∀ (k : Nat) (st : (Nat → Bool) × (Nat → Bool)),
          Circ.denote ((v, k) :: env) aenv b st = Circ.denote ((v, k) :: env') aenv b st :=
        fun _ st ↦ ih hb _ _ aenv st
      simp only [Circ.denote, isLitE_eval n hn env env' aenv aenv, hck, hqk, hbk]

private theorem foldl_congr_mem {α β : Type _} (f g : α → β → α) :
    ∀ (l : List β) (a : α), (∀ a, ∀ b ∈ l, f a b = g a b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
      rw [List.foldl_cons, List.foldl_cons, h a b (by simp)]
      exact foldl_congr_mem f g l _ (fun a' b' hb' ↦ h a' b' (by simp [hb']))

/-- A parity leaf that does not read the binder denotes the same with the binder bound. -/
theorem parLeaf_denote_cons (v : String) (k : Nat) (env : VarEnv) (aenv : ArrEnv) (b : Circ)
    (h : FormalRV.QParam.parKeeps v b = true) (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote ((v, k) :: env) aenv b s = Circ.denote env aenv b s := by
  have hpb : Circ.parBody b = true := by
    simp only [FormalRV.QParam.parKeeps, Bool.and_eq_true] at h; exact h.1
  have hv : v ∉ Circ.freeVars [] b := by
    simp only [FormalRV.QParam.parKeeps, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact h.2
  match b, hpb with
  | .X q, _ =>
      simp only [Circ.freeVars] at hv
      simp only [Circ.denote, FormalRV.QParam.EmbedMap.eval_cons_notFree q v k env aenv hv]
  | .CX a c, _ =>
      simp only [Circ.freeVars, List.mem_append, not_or] at hv
      simp only [Circ.denote, FormalRV.QParam.EmbedMap.eval_cons_notFree a v k env aenv hv.1,
        FormalRV.QParam.EmbedMap.eval_cons_notFree c v k env aenv hv.2]
  | .Rz _ _, _ => rfl
  | .ctrl a (.Rz _ _), _ =>
      simp only [Circ.freeVars, List.mem_append, not_or] at hv
      simp only [Circ.denote, FormalRV.QParam.EmbedMap.eval_cons_notFree a v k env aenv hv.1]

/-- **★★★★★★ `instantiate` PRESERVES `denote`.**  The gateway to the 27 measurement-bearing gadgets:
a `denote`-rail value theorem about a gadget BODY transports to the instantiated program.

⚠ Note what is NOT hypothesised: no `arrSyms = []`.  `denote` consults the same `ArrEnv`
`instantiate` does, so a table-driven `ite` resolves identically on both sides — the restriction
`applyNat_instantiate_eq` carries is an artifact of `applyNat`'s empty-`ArrEnv` blindness. -/
theorem denote_instantiate_eq (genv : GadgetEnv) (aenv : ArrEnv) :
    ∀ (fuel : Nat) (c : Circ), c.noCall = true → depth c < fuel →
      ∀ (env : VarEnv) (s : (Nat → Bool) × (Nat → Bool)),
        Circ.denote env aenv (Circ.instantiate genv aenv fuel env c) s
          = Circ.denote env aenv c s := by
  intro fuel
  induction fuel with
  | zero => intro c _ hd; exact absurd hd (Nat.not_lt_zero _)
  | succ n ih =>
      intro c hnc hd env s
      cases c with
      | skip => rfl
      | X q => rfl
      | H q => rfl
      | Rz a b => rfl
      | measure a b => rfl
      | prim m args => rfl
      | CX a b => rfl
      | CCX a b c => rfl
      | call m args => simp [Circ.noCall] at hnc
      | cif c b =>
          show (if s.2 ((GExpr.lit (c.eval env aenv)).eval env aenv)
                then Circ.denote env aenv (Circ.instantiate genv aenv n env b) s else s) = _
          rw [ih b hnc (Nat.lt_of_succ_lt_succ hd) env s]
          rfl
      | ctrl c b =>
          show (if s.1 ((GExpr.lit (c.eval env aenv)).eval env aenv)
                then Circ.denote env aenv (Circ.instantiate genv aenv n env b) s else s) = _
          rw [ih b hnc (Nat.lt_of_succ_lt_succ hd) env s]
          rfl
      | embed o b =>
          have hd' : depth b < n := Nat.lt_of_succ_lt_succ hd
          show (fun i => if (GExpr.lit (o.eval env aenv)).eval env aenv ≤ i
                  then (Circ.denote env aenv (Circ.instantiate genv aenv n env b)
                        (fun j => s.1 (j + (GExpr.lit (o.eval env aenv)).eval env aenv), s.2)).1
                        (i - (GExpr.lit (o.eval env aenv)).eval env aenv)
                  else s.1 i,
                (Circ.denote env aenv (Circ.instantiate genv aenv n env b)
                  (fun j => s.1 (j + (GExpr.lit (o.eval env aenv)).eval env aenv), s.2)).2) = _
          rw [ih b hnc hd' env _]
          rfl
      | seq a b =>
          simp only [Circ.noCall, Bool.and_eq_true] at hnc
          have hda : depth a < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_lt_succ hd)
          have hdb : depth b < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_succ_lt_succ hd)
          show Circ.denote env aenv (Circ.instantiate genv aenv n env b)
            (Circ.denote env aenv (Circ.instantiate genv aenv n env a) s) = _
          rw [ih a hnc.1 hda env s, ih b hnc.2 hdb env _]
          rfl
      | ite p x y =>
          simp only [Circ.noCall, Bool.and_eq_true] at hnc
          have hdx : depth x < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_lt_succ hd)
          have hdy : depth y < n :=
            Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_succ_lt_succ hd)
          show Circ.denote env aenv (if p.eval env aenv
                 then Circ.instantiate genv aenv n env x else Circ.instantiate genv aenv n env y) s
            = (if p.eval env aenv then Circ.denote env aenv x s else Circ.denote env aenv y s)
          by_cases hp : p.eval env aenv = true
          · rw [if_pos hp, if_pos hp]; exact ih x hnc.1 hdx env s
          · rw [if_neg hp, if_neg hp]; exact ih y hnc.2 hdy env s
      | forRange v lo hi b =>
          have hdb : depth b < n := Nat.lt_of_succ_lt_succ hd
          have hcall := hasCall_false_of_noCall b hnc
          rw [instantiate_forRange, denote_foldl_seq]
          show (List.range _).foldl
            (fun st k => Circ.denote env aenv
              (Circ.instantiate genv aenv n ((v, lo.eval env aenv + k) :: env) b) st)
            (Circ.denote env aenv Circ.skip s) = _
          refine foldl_congr_fn _ _ (fun st k => ?_) _ _
          rw [denote_env_congr _ (ground_instantiate genv aenv n b hcall hdb _) env _ aenv st]
          exact ih b hnc hdb _ st
      | forRangeH v lo hi b =>
          have hdb : depth b < n := Nat.lt_of_succ_lt_succ hd
          have hcall := hasCall_false_of_noCall b hnc
          rw [instantiate_forRangeH, denote_foldr_seq]
          show (List.range _).foldl
            (fun st k => Circ.denote env aenv
              (Circ.instantiate genv aenv n ((v, lo.eval env aenv + k) :: env) b) st) s = _
          refine foldl_congr_fn _ _ (fun st k => ?_) _ _
          rw [denote_env_congr _ (ground_instantiate genv aenv n b hcall hdb _) env _ aenv st]
          exact ih b hnc hdb _ st
      | forRangeDown v hi b =>
          have hdb : depth b < n := Nat.lt_of_succ_lt_succ hd
          have hcall := hasCall_false_of_noCall b hnc
          rw [instantiate_forRangeDown, denote_foldl_seq]
          show ((List.range _).reverse).foldl
            (fun st k => Circ.denote env aenv
              (Circ.instantiate genv aenv n ((v, k) :: env) b) st)
            (Circ.denote env aenv Circ.skip s) = _
          refine foldl_congr_fn _ _ (fun st k => ?_) _ _
          rw [denote_env_congr _ (ground_instantiate genv aenv n b hcall hdb _) env _ aenv st]
          exact ih b hnc hdb _ st
      -- ★ the per-record `cif` chain denotes the record parity's per-record fold, cell by cell.
      | cifPar v n0 c q b =>
          have hdb : depth b < n := Nat.lt_of_succ_lt_succ hd
          have hcall := hasCall_false_of_noCall b hnc
          show Circ.denote env aenv
            (if Circ.parBody b && !((Circ.freeVars [] b).contains v) then _ else _) s = _
          split
          · rename_i hkp
            have hB := ground_instantiate genv aenv n b hcall hdb env
            simp only [Circ.denote]
            refine foldl_congr_mem _ _ _ _ (fun acc k hk' ↦ ?_)
            have hkN : k < n0.eval env aenv := List.mem_range.mp hk'
            rw [FormalRV.QParam.parSel_read v _ hkN, FormalRV.QParam.parTable_read v _ hkN,
              denote_env_congr _ hB ((v, k) :: env) env aenv acc, ih b hnc hdb env acc,
              parLeaf_denote_cons v k env aenv b hkp acc]
          show Circ.denote env aenv ((List.range (n0.eval env aenv)).foldl
              (fun acc k => Circ.seq acc (if q.eval ((v, k) :: env) aenv
                 then Circ.cif (.lit (c.eval ((v, k) :: env) aenv))
                        (Circ.instantiate genv aenv n ((v, k) :: env) b)
                 else Circ.skip)) Circ.skip) s = _
          rw [denote_foldl_seq]
          show _ = (List.range (n0.eval env aenv)).foldl
            (fun acc k => if q.eval ((v, k) :: env) aenv then
              (if acc.2 (c.eval ((v, k) :: env) aenv) then Circ.denote ((v, k) :: env) aenv b acc
               else acc) else acc) s
          refine foldl_congr_fn _ _ (fun st k => ?_) _ _
          by_cases hq : q.eval ((v, k) :: env) aenv = true
          · simp only [hq, if_true]
            show (if st.2 ((GExpr.lit (c.eval ((v, k) :: env) aenv)).eval env aenv)
                  then Circ.denote env aenv (Circ.instantiate genv aenv n ((v, k) :: env) b) st
                  else st) = _
            rw [denote_env_congr _ (ground_instantiate genv aenv n b hcall hdb _) env _ aenv st,
              ih b hnc hdb _ st]
            rfl
          · simp only [hq, Bool.false_eq_true, if_false]
            rfl

/-! ## §6. ANTI-VACUITY and ATTRIBUTABLE NEGATIVE CONTROLS

Each control below is written against the SPECIFIC defect the section above repairs. -/

/-- A witness: a two-gate ground circuit really is ground. -/
theorem ground_witness : ground (Circ.seq (Circ.CX (.lit 0) (.lit 1)) (Circ.X (.lit 2))) = true :=
  rfl

/-- **The frozen cascade's own shape is NOT ground** — a `forRange` over an `ite` on a table read.
So §4 says nothing about it directly; §3 is what has to be applied first.  This is the exact
shape of `vocabGadgets`' `lookupPP` body. -/
theorem cascade_shape_is_not_ground :
    ground (Circ.forRange "S" (.lit 0) (.pow (.lit 2) (.var "a"))
      (Circ.ite (GPred.testBit (.idx "Tanf" (.var "S")) (.lit 0))
        (Circ.CX (.var "ppBase") (.lit 7)) Circ.skip)) = false := rfl

/-- **★ THE DEFECT, EXHIBITED.  On the un-instantiated cascade shape `applyNat` is the IDENTITY**,
because the table read evaluates to `0` at the empty `ArrEnv` and `testBit 0 _` is `false`.  This
is the concrete form of "a value theorem on the frozen AST is about a circuit that does nothing".
The `Tanf` here is bound to a table whose every entry has bit 0 SET, so the emitted circuit ought
to flip wire 7 — and does not. -/
theorem applyNat_on_uninstantiated_cascade_is_identity (f : Nat → Bool) :
    Circ.applyNat [("a", 2), ("ppBase", 5)]
      (Circ.forRange "S" (.lit 0) (.pow (.lit 2) (.var "a"))
        (Circ.ite (GPred.testBit (.idx "Tanf" (.var "S")) (.lit 0))
          (Circ.CX (.var "ppBase") (.lit 7)) Circ.skip)) f = f := rfl

/-- ...and after `instantiate` at the SAME table the circuit is ground, so §4 applies to it. -/
theorem instantiated_cascade_is_ground :
    ground (Circ.instantiate [] [("Tanf", fun _ => 1)] 4 [("a", 2), ("ppBase", 5)]
      (Circ.forRange "S" (.lit 0) (.pow (.lit 2) (.var "a"))
        (Circ.ite (GPred.testBit (.idx "Tanf" (.var "S")) (.lit 0))
          (Circ.CX (.var "ppBase") (.lit 7)) Circ.skip))) = true := rfl

/-- **★★ ...and it is NO LONGER the identity.**  Four `CX (5) (7)` fire (one per `S < 2^2`), so
wire 7 is flipped four times — back to itself.  Stating it at `2^a = 3` rows would flip an odd
number of times; the point of this control is that the emitted term is now a real chain, which
`instantiated_cascade_gate_count` measures. -/
theorem instantiated_cascade_emits :
    (Circ.instantiate [] [("Tanf", fun _ => 1)] 4 [("a", 2), ("ppBase", 5)]
      (Circ.forRange "S" (.lit 0) (.pow (.lit 2) (.var "a"))
        (Circ.ite (GPred.testBit (.idx "Tanf" (.var "S")) (.lit 0))
          (Circ.CX (.var "ppBase") (.lit 7)) Circ.skip))).wires [] [] = [5, 7, 5, 7, 5, 7, 5, 7] :=
  rfl

/-- **★★★ THE NEGATIVE CONTROL, ATTRIBUTABLE.**  Instantiating the SAME cascade at an `ArrEnv`
that does not bind `Tanf` emits a circuit that is equally ground and touches NO wires — the
`GE2021Paper.lean:1377-1382` failure mode, where instantiation destroys the evidence of the
unbound table.  So groundness is a licence to reason on the bit-value rail, NOT a certificate
that the emitted circuit is the intended one; the `aenv` must be checked separately. -/
theorem unbound_table_instantiates_to_nothing :
    (Circ.instantiate [] [] 4 [("a", 2), ("ppBase", 5)]
      (Circ.forRange "S" (.lit 0) (.pow (.lit 2) (.var "a"))
        (Circ.ite (GPred.testBit (.idx "Tanf" (.var "S")) (.lit 0))
          (Circ.CX (.var "ppBase") (.lit 7)) Circ.skip))).wires [] [] = [] := rfl

/-- **The fuel hypothesis is load-bearing**: at `fuel = 0` `instantiate` is the identity, so the
un-instantiated (non-ground) shape comes straight back out. -/
theorem fuel_zero_is_not_ground :
    ground (Circ.instantiate [] [("Tanf", fun _ => 1)] 0 [("a", 2), ("ppBase", 5)]
      (Circ.forRange "S" (.lit 0) (.pow (.lit 2) (.var "a"))
        (Circ.ite (GPred.testBit (.idx "Tanf" (.var "S")) (.lit 0))
          (Circ.CX (.var "ppBase") (.lit 7)) Circ.skip))) = false := rfl

/-- **The `hasCall` hypothesis is load-bearing**: a call to a gadget missing from `genv` survives
`instantiate` verbatim and is not ground. -/
theorem missing_gadget_is_not_ground :
    ground (Circ.instantiate [] [] 8 [] (Circ.call "nosuch" [.lit 1] MapExpr.idM)) = false := rfl

/-- **`applyNat` really can differ between two variable environments on a NON-ground circuit** —
so §2 is not vacuous. -/
theorem applyNat_env_matters_without_ground :
    Circ.applyNat [("q", 0)] (Circ.X (.var "q")) (fun _ => false)
      ≠ Circ.applyNat [("q", 1)] (Circ.X (.var "q")) (fun _ => false) := by
  intro h
  have := congrFun h 0
  simp [Circ.applyNat, setBit, nexpr_eval] at this

/-- ...and that circuit is exactly the one §2 excludes. -/
theorem the_excluded_circuit : ground (Circ.X (.var "q")) = false := rfl

/-- **★★★ §5b's `arrSyms = []` HYPOTHESIS IS LOAD-BEARING, and the witness is the frozen cascade's
own shape.**  On a table-reading `ite`, `instantiate` and `applyNat` genuinely DISAGREE: instantiate
resolves the guard at the supplied `aenv` and emits the `CX`, while `applyNat` on the raw AST reads
the table as `0` and selects `skip`.  Wire 7 ends `true` on one side and `false` on the other. -/
theorem instantiate_changes_meaning_on_a_table_read :
    Circ.applyNat [("S", 0)]
        (Circ.instantiate [] [("Tanf", fun _ => 1)] 2 [("S", 0)]
          (Circ.ite (GPred.testBit (.idx "Tanf" (.var "S")) (.lit 0))
            (Circ.X (.lit 7)) Circ.skip)) (fun _ => false) 7 = true
      ∧ Circ.applyNat [("S", 0)]
          (Circ.ite (GPred.testBit (.idx "Tanf" (.var "S")) (.lit 0))
            (Circ.X (.lit 7)) Circ.skip) (fun _ => false) 7 = false := ⟨rfl, rfl⟩

/-- ...and that circuit is exactly the one §5b excludes: its `arrSyms` is not empty. -/
theorem the_excluded_table_read :
    (Circ.ite (GPred.testBit (.idx "Tanf" (.var "S")) (.lit 0))
      (Circ.X (.lit 7)) Circ.skip).arrSyms = ["Tanf"] := rfl

/-- **§5b's `basisDefined` hypothesis is load-bearing too**: on a `call`, `applyNat` is the identity
while `instantiate` inlines the gadget and the gate fires. -/
theorem instantiate_changes_meaning_on_a_call :
    Circ.applyNat [] (Circ.instantiate [{ name := "g", params := [], body := Circ.X (.lit 3) }]
        [] 2 [] (Circ.call "g" [] MapExpr.idM)) (fun _ => false) 3 = true
      ∧ Circ.applyNat [] (Circ.call "g" [] MapExpr.idM) (fun _ => false) 3 = false := ⟨rfl, rfl⟩

/-- **`ground` is STRICTLY stronger than `wellScoped [] []`**, so `ground_wellScoped` is a genuine
one-way refinement and must not be quoted as a characterisation.  `X (1 + 2)` is closed — no free
variables, no array symbols — yet not literal, so it is outside `instantiate`'s image. -/
theorem wellScoped_is_strictly_weaker :
    (Circ.X (.add (.lit 1) (.lit 2))).wellScoped [] [] = true
      ∧ ground (Circ.X (.add (.lit 1) (.lit 2))) = false := ⟨rfl, rfl⟩

end FormalRV.Shor.ProgramAdapters.CircGround

#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.isLitE_eval
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.isLitE_arrSyms
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.isLitE_freeVars
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.ground_arrSyms
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.ground_freeVars
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.ground_wellScoped
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_env_congr
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.ground_reverse
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.ground_instantiate
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.ground_applyNatDefined
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.ground_denote_eq_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.instantiate_denote_eq_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_foldl_seq_skip
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_foldr_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.foldl_congr_fn
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.instantiate_forRange
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.instantiate_forRangeDown
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.instantiate_ite
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.instantiate_CX
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_instantiate_forRange
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_instantiate_forRangeDown
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_instantiate_ite
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_instantiate_CX
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_instantiate_skip
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.ground_witness
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.cascade_shape_is_not_ground
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_on_uninstantiated_cascade_is_identity
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.instantiated_cascade_is_ground
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.instantiated_cascade_emits
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.unbound_table_instantiates_to_nothing
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.fuel_zero_is_not_ground
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.missing_gadget_is_not_ground
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_env_matters_without_ground
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.the_excluded_circuit
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.wellScoped_is_strictly_weaker
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.basisDefined_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_instantiate_eq
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.instantiate_changes_meaning_on_a_table_read
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.the_excluded_table_read
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.instantiate_changes_meaning_on_a_call
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_inert
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.inert_instantiate
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.applyNat_instantiate_inert
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.depth_substE
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.instantiate_forRangeH
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.denote_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.denote_foldr_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.hasCall_false_of_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.denote_env_congr
#verify_clean FormalRV.Shor.ProgramAdapters.CircGround.denote_instantiate_eq
