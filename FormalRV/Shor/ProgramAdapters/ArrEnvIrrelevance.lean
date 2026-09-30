/-
  FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance
  ═══════════════════════════════════════════════
  CERTIFICATE tier.  ★ **A program that reads no table has an `ArrEnv`-independent semantics.**

  (Not TRANSLATION, despite being a rail bridge: it consumes `Contract.Instances.CircIR`, which is
  SEMANTICS, and TRANSLATION sits below SEMANTICS.  The default `*` → CERTIFICATE is correct.)

  ## The problem this solves

  `CircIR.denote_eq_applyNat` (`Contract/Instances/CircIR.lean:245`) — the only bridge between the
  two reversible rails — is stated at `aenv = []`, and its docstring explains why: `Circ.applyNat`
  evaluates index expressions at the EMPTY `ArrEnv`, so for a table-reading gadget the two
  semantics genuinely differ and no such lemma should exist.

  That is correct as far as it goes, but it makes the bridge unusable exactly where it is needed.
  GE2021's composites run under `aenv = arrs` (the QROM's table is in there).  The runway ADDER
  inside them reads no table at all — yet `denote_eq_applyNat` cannot be applied to it, because
  the ambient `aenv` is not `[]`.  Every `applyNat`-rail value theorem about `rwAdder` is therefore
  stranded one rewrite away from the composite that needs it.

  ## The decomposition

  The blocking condition is not "the ambient environment is empty" but "THIS SUBPROGRAM does not
  read it".  The language already has that predicate: `Circ.arrSyms` (`GateLang.lean:615`), and
  `Circ.applyNatDefined = basisDefined && classicalFree && arrSyms.isEmpty` (`:795`) already
  demands it.  So rather than redo `denote_eq_applyNat`'s eighteen-arm induction at a general
  `aenv`, this module proves the orthogonal fact

      `arrSyms c = []  →  denote env aenv c s = denote env [] c s`

  and gets the generalised bridge as a two-line corollary.  The congruence lemmas for `GExpr` and
  `GPred` are separately useful — nothing in the tree said an array-free expression evaluates
  independently of the array environment.

  ## Obligation purity

  No obligation is discharged here: no `Interp` is instantiated, no `FunctionalCorrect` is proved.
  It is a congruence about the language's own semantics, which is why it sits beside the other rail
  bridges rather than in a gadget folder.
-/
import FormalRV.QParam.GateLang
import FormalRV.Contract.Instances.CircIR
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. Expressions -/

/-- **An array-free expression evaluates independently of the array environment.**

`GExpr.arrSyms` names `.idx` and nothing else, so `arrSyms = []` says the expression contains no
table read at all. -/
theorem gexpr_eval_congr : ∀ (e : GExpr), e.arrSyms = [] →
    ∀ (env : VarEnv) (aenv aenv' : ArrEnv), e.eval env aenv = e.eval env aenv' := by
  intro e
  induction e with
  | var v => intro _ _ _ _; rfl
  | lit n => intro _ _ _ _; rfl
  | add a b iha ihb =>
      intro h env x y
      simp only [FormalRV.Symbolic.NExpr.arrSyms, List.append_eq_nil_iff] at h
      show a.eval env x + b.eval env x = a.eval env y + b.eval env y
      rw [iha h.1 env x y, ihb h.2 env x y]
  | sub a b iha ihb =>
      intro h env x y
      simp only [FormalRV.Symbolic.NExpr.arrSyms, List.append_eq_nil_iff] at h
      show a.eval env x - b.eval env x = a.eval env y - b.eval env y
      rw [iha h.1 env x y, ihb h.2 env x y]
  | mul a b iha ihb =>
      intro h env x y
      simp only [FormalRV.Symbolic.NExpr.arrSyms, List.append_eq_nil_iff] at h
      show a.eval env x * b.eval env x = a.eval env y * b.eval env y
      rw [iha h.1 env x y, ihb h.2 env x y]
  | div a b iha ihb =>
      intro h env x y
      simp only [FormalRV.Symbolic.NExpr.arrSyms, List.append_eq_nil_iff] at h
      show a.eval env x / b.eval env x = a.eval env y / b.eval env y
      rw [iha h.1 env x y, ihb h.2 env x y]
  | pow a b iha ihb =>
      intro h env x y
      simp only [FormalRV.Symbolic.NExpr.arrSyms, List.append_eq_nil_iff] at h
      show a.eval env x ^ b.eval env x = a.eval env y ^ b.eval env y
      rw [iha h.1 env x y, ihb h.2 env x y]
  | mod a b iha ihb =>
      intro h env x y
      simp only [FormalRV.Symbolic.NExpr.arrSyms, List.append_eq_nil_iff] at h
      show a.eval env x % b.eval env x = a.eval env y % b.eval env y
      rw [iha h.1 env x y, ihb h.2 env x y]
  | ifLt p q a b ihp ihq iha ihb =>
      intro h env x y
      simp only [FormalRV.Symbolic.NExpr.arrSyms, List.append_eq_nil_iff] at h
      show (if p.eval env x < q.eval env x then a.eval env x else b.eval env x)
          = (if p.eval env y < q.eval env y then a.eval env y else b.eval env y)
      rw [ihp h.1.1.1 env x y, ihq h.1.1.2 env x y, iha h.1.2 env x y, ihb h.2 env x y]
  | idx n i _ => intro h; exact absurd h (by simp [FormalRV.Symbolic.NExpr.arrSyms])
  -- ★ A RECORD BAND NAMES AN ARRAY TOO — the RESERVED key `recRegsArr` its contents come from
  --   (`GateLang.lean`, `GExpr.recBand`).  So `arrSyms = []` is impossible for it, exactly as for
  --   `.idx`, and the hypothesis is again absurd.  ⚠ That is not a technicality: were the arm to
  --   hide the key, this theorem would be FALSE of it — the value moves when the `ArrEnv` does.
  | tableMax n i _ => intro h; exact absurd h (by simp [FormalRV.Symbolic.NExpr.arrSyms])
  -- ★ A RECORD BAND NAMES AN ARRAY TOO — the RESERVED key `recRegsArr` its contents come from
  --   (`GateLang.lean`, `GExpr.recBand`).  So `arrSyms = []` is impossible for it, exactly as for
  --   `.idx`, and the hypothesis is again absurd.  ⚠ That is not a technicality: were the arm to
  --   hide the key, this theorem would be FALSE of it — the value moves when the `ArrEnv` does.
  | recBand lo hi st _ _ _ => intro h; exact absurd h (by simp [FormalRV.Symbolic.NExpr.arrSyms])

/-- The `GPred` companion. -/
theorem gpred_eval_congr : ∀ (p : GPred), p.arrSyms = [] →
    ∀ (env : VarEnv) (aenv aenv' : ArrEnv), p.eval env aenv = p.eval env aenv' := by
  intro p
  cases p with
  | testBit c n =>
      intro h env x y
      simp only [GPred.arrSyms, List.append_eq_nil_iff] at h
      show (c.eval env x).testBit (n.eval env x) = (c.eval env y).testBit (n.eval env y)
      rw [gexpr_eval_congr c h.1 env x y, gexpr_eval_congr n h.2 env x y]
  | isZero e =>
      intro h env x y
      show (e.eval env x == 0) = (e.eval env y == 0)
      rw [gexpr_eval_congr e h env x y]
  | nonzero e =>
      intro h env x y
      show (e.eval env x != 0) = (e.eval env y != 0)
      rw [gexpr_eval_congr e h env x y]

/-! ## §2. ★★★ THE PROGRAM CONGRUENCE -/

/-- `foldl` respects a pointwise-equal step function.  Local because the loop arms need it three
times and nothing in scope states it. -/
private theorem foldl_congr_fn {A B : Type} (f g : A → B → A) (h : ∀ a b, f a b = g a b) :
    ∀ (l : List B) (a : A), l.foldl f a = l.foldl g a := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x xs ih =>
      intro a
      show xs.foldl f (f a x) = xs.foldl g (g a x)
      rw [h a x, ih]

/-- **★★★ A program that names no array denotes the same under every `ArrEnv`.**

Eighteen arms; the only content is that each index expression is array-free (§1) and that the
three loop forms and `seq`/`ctrl`/`embed`/`ite` propagate the hypothesis. -/
theorem denote_congr : ∀ (c : Circ), c.arrSyms = [] →
    ∀ (env : VarEnv) (aenv aenv' : ArrEnv) (s : (Nat → Bool) × (Nat → Bool)),
      Circ.denote env aenv c s = Circ.denote env aenv' c s := by
  intro c
  induction c with
  | skip => intro _ _ _ _ _; rfl
  | H q => intro _ _ _ _ _; rfl
  | Rz q k => intro _ _ _ _ _; rfl
  | prim n args => intro _ _ _ _ _; rfl
  | call n args => intro _ _ _ _ _; rfl
  | X q =>
      intro h env x y s
      show (fun j => if j = q.eval env x then !(s.1 (q.eval env x)) else s.1 j, s.2) = _
      rw [gexpr_eval_congr q h env x y]
      rfl
  | CX a b =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show (fun j => if j = b.eval env x then xor (s.1 (b.eval env x)) (s.1 (a.eval env x))
              else s.1 j, s.2) = _
      rw [gexpr_eval_congr a h.1 env x y, gexpr_eval_congr b h.2 env x y]
      rfl
  | CCX a b c =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show (fun j => if j = c.eval env x
              then xor (s.1 (c.eval env x)) (s.1 (a.eval env x) && s.1 (b.eval env x))
              else s.1 j, s.2) = _
      rw [gexpr_eval_congr a h.1.1 env x y, gexpr_eval_congr b h.1.2 env x y,
        gexpr_eval_congr c h.2 env x y]
      rfl
  | measure q c =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show (s.1, fun j => if j = c.eval env x then s.1 (q.eval env x) else s.2 j) = _
      rw [gexpr_eval_congr q h.1 env x y, gexpr_eval_congr c h.2 env x y]
      rfl
  | cif c b ih =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show (if s.2 (c.eval env x) then Circ.denote env x b s else s) = _
      rw [gexpr_eval_congr c h.1 env x y, ih h.2 env x y s]
      rfl
  | ctrl q b ih =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show (if s.1 (q.eval env x) then Circ.denote env x b s else s) = _
      rw [gexpr_eval_congr q h.1 env x y, ih h.2 env x y s]
      rfl
  | embed o b ih =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show (fun i => if o.eval env x ≤ i
              then (Circ.denote env x b (fun j => s.1 (j + o.eval env x), s.2)).1
                     (i - o.eval env x)
              else s.1 i,
            (Circ.denote env x b (fun j => s.1 (j + o.eval env x), s.2)).2) = _
      rw [gexpr_eval_congr o h.1 env x y, ih h.2 env x y _]
      rfl
  | ite p a b iha ihb =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show (if p.eval env x then Circ.denote env x a s else Circ.denote env x b s) = _
      rw [gpred_eval_congr p h.1.1 env x y, iha h.1.2 env x y s, ihb h.2 env x y s]
      rfl
  | seq a b iha ihb =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show Circ.denote env x b (Circ.denote env x a s) = _
      rw [iha h.1 env x y s, ihb h.2 env x y _]
      rfl
  | forRange v lo hi b ih =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show (List.range (hi.eval env x - lo.eval env x)).foldl
          (fun acc k => Circ.denote ((v, lo.eval env x + k) :: env) x b acc) s = _
      rw [gexpr_eval_congr lo h.1.1 env x y, gexpr_eval_congr hi h.1.2 env x y]
      exact foldl_congr_fn _ _ (fun acc k => ih h.2 _ x y acc) _ s
  | forRangeH v lo hi b ih =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show (List.range (hi.eval env x - lo.eval env x)).foldl
          (fun acc k => Circ.denote ((v, lo.eval env x + k) :: env) x b acc) s = _
      rw [gexpr_eval_congr lo h.1.1 env x y, gexpr_eval_congr hi h.1.2 env x y]
      exact foldl_congr_fn _ _ (fun acc k => ih h.2 _ x y acc) _ s
  | forRangeDown v hi b ih =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show ((List.range (hi.eval env x)).reverse).foldl
          (fun acc k => Circ.denote ((v, k) :: env) x b acc) s = _
      rw [gexpr_eval_congr hi h.1 env x y]
      exact foldl_congr_fn _ _ (fun acc k => ih h.2 _ x y acc) _ s
  | cifPar v n c q b ih =>
      intro h env x y s
      simp only [Circ.arrSyms, List.append_eq_nil_iff] at h
      show (List.range (n.eval env x)).foldl
          (fun acc k => if q.eval ((v, k) :: env) x then
              (if acc.2 (c.eval ((v, k) :: env) x) then Circ.denote ((v, k) :: env) x b acc else acc)
            else acc) s = _
      rw [gexpr_eval_congr n h.1.1.1 env x y]
      exact foldl_congr_fn _ _ (fun acc k => by
        simp only [gpred_eval_congr q h.1.2 ((v, k) :: env) x y,
          gexpr_eval_congr c h.1.1.2 ((v, k) :: env) x y, ih h.2 ((v, k) :: env) x y acc]) _ s

/-! ## §3. ★★★ THE GENERALISED BRIDGE -/

/-- **★★★ `denote` refines `applyNat` under ANY array environment**, provided the subprogram reads
no array.

This is `CircIR.denote_eq_applyNat` with its `aenv = []` restriction removed — the restriction was
never about the ambient environment, only about whether the program touches it.  `applyNatDefined`
already demands `arrSyms.isEmpty`, so no new hypothesis is introduced: this strictly generalises
the existing lemma. -/
theorem denote_eq_applyNat_of_applyNatDefined (c : Circ) (h : c.applyNatDefined = true)
    (env : VarEnv) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv c s = (Circ.applyNat env c s.1, s.2) := by
  simp only [Circ.applyNatDefined, Bool.and_eq_true, List.isEmpty_iff] at h
  rw [denote_congr c h.2 env aenv [] s]
  exact FormalRV.Contract.CircIR.denote_eq_applyNat c h.1.2 env s

/-! ## §2. ANTI-VACUITY — the hypothesis is doing work

`arrSyms = []` is not automatic, and §1 is false without it. -/

/-- **A table-reading expression really does depend on the environment.**  `T[0]` evaluates to `7`
under one `ArrEnv` and `0` under another, so §1's hypothesis is load-bearing, not decoration. -/
theorem gexpr_eval_not_congr_without_hypothesis :
    (GExpr.idx "T" (.lit 0)).eval [] [("T", fun _ => 7)]
      ≠ (GExpr.idx "T" (.lit 0)).eval [] [] := by decide

/-- ...and that expression is exactly the one §1 excludes. -/
theorem the_excluded_expression : (GExpr.idx "T" (.lit 0)).arrSyms ≠ [] := by decide

end FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance

#verify_clean FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_congr
#verify_clean FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gpred_eval_congr
#verify_clean FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_congr
#verify_clean FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
#verify_clean FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.gexpr_eval_not_congr_without_hypothesis
#verify_clean FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.the_excluded_expression
