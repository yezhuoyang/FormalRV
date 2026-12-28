import FormalRV.Audit.Textbook.Semantic.Composition.RowClose
-- the analytic core of the `outcomes` line: `Shor_correct_var_relaxed_invFact` proves
--   `probability_of_success ≥ 4 / (π² · invFact N)` unconditionally, over `BasicSettingRelaxed`,
--   which is byte-identical to this artifact's own `BasicSetting`.  (`invFact N` is the largest `k`
--   with `k! ≤ N`.  The row uses this bound rather than the textbook `κ / (log₂ N)⁴`, which the
--   rotation synthesis error of the compiled program exceeds at RSA-2048.)
import FormalRV.Shor.VerifiedShor.RelaxedQPEInvFact
import FormalRV.Audit.Semantic.Shared.Composition.ShorSucceedsWithBoundedProbability

/-!
# Textbook Shor: the `shor` row's hypotheses decoded from the parsed `requires`

`RowClose.shor_correct` concludes `specTriple shShorReq …` but takes its precondition as
hand-written ℕ hypotheses (`1 ≤ bits`, `m + 4·bits + 3 ≤ rec`, `rec + m + m ≤ dim`, `1 < N`,
`2·N ≤ 2^bits`, `(a·ainv) % N = 1`). Since `SProp'.holds` compares at ℤ, a ℕ restatement is a
different proposition that happens to read the same. This module derives all of them from the parse:
`shCons_decode` decodes the consequent, `shAnt_decode` the antecedent, `shor_pre_gives` the row's
hypotheses, and `shor_correct_from_the_parsed_requires` states the row from the parsed `requires`.
It also pins the continued-fraction `define`s and the `outcomes` column to the parse (§10:
`sh_outcomes_pin`, `rFound_decode`, `rFound_is_r_found`), shows the record base is forced by the
parse (§9: `shor_blockCtx_recBase`, `shorGrounding_at_blockCtx`), and proves the outcomes row
`vanillaShor_outcomes_row` on top of the analytic core `Shor_correct_var_relaxed_invFact` (success
at least `4 / (π² · invFact N)`, over `BasicSettingRelaxed`). `Parse` builds on `shCons_decode`.

## The parse (§2)

`shShorReq.requires` is `SProp'.imp shAnt shCons` (`shor_requires_split`). The `define`s are
macro-expanded by the reader, so `BasicSetting`, `Order` and `CircuitSizing` are not in `shDefs`;
they are inline `SProp'` trees, spelled here and pinned to the artifact by `rfl`, so a change to the
`.prog` text breaks the pin.

## `1 < N` needs the antecedent

The consequent gives `1 ≤ bits`, `2·N ≤ 2^bits`, `(a·ainv) % N = 1`, the two width bounds, `0 < m`
and `a % N ≠ 1`; none of them forces `1 < N` (`N = 0` and `N = 1` satisfy all of them). `1 < N`
comes from the antecedent's `0 < a ∧ a < N`, so the row must be given an `r` at which `BasicSetting`
holds, which is Shor's own premise and what the artifact's `∀ r < N . BasicSetting(…) → …` says.
`shor_pre_is_load_bearing`, `shor_guard_excludes_a_non_order` and
`shor_guard_excludes_something_at_the_smallest_legal_setting` are the controls.
-/

open FormalRV.Audit.ShorSucceedsWithBoundedProbability (vanillaShorBound)

namespace FormalRV.QParamSpec.CorpusShorRow.ReqDecode

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShorRow
open FormalRV.Framework
open FormalRV.QParam (elabAt)
open Matrix   -- `ᴴ` (conjugate transpose), as `FormalRV/QParamSpec/Basis/Rail.lean` opens it
open FormalRV.Framework.BaseCom (c_eval)

/-! # §1  The eliminators live on the rail

`le_of_holds` / `lt_of_holds` / `eq_of_holds` / `ne_of_holds` were written here first and then
hoisted to `FormalRV/QParamSpec/Basis/Rail.lean` §6d, beside the `valN_*` family and beside the four
`holds_*` constructors — which had been proved in four files, ten copies, byte for byte.  This file
uses the rail's copy through the `open FormalRV.QParamSpec.BasisRail` above; there is no second
spelling. -/

/-! # §2  The parse, spelled and pinned

These two `def`s are a spelling of the artifact, never a second source of truth:
`shor_requires_split` proves by `rfl` that `shShorReq.requires` is `imp shAnt shCons`. -/

/-- `BasicSetting(a, r, N, m, bits)`, macro-expanded exactly as the reader expands it. -/
def shAnt : SProp' :=
  .and (.cmp .lt (.lit 0) (.var "a"))
    (.and (.cmp .lt (.var "a") (.var "N"))
      (.and
        (.and (.cmp .lt (.lit 0) (.var "r"))
          (.and (.cmp .eq (.mod (.pow (.var "a") (.var "r")) (.var "N")) (.lit 1))
            (.allLt "s" (.var "r")
              (.imp (.cmp .lt (.lit 0) (.var "s"))
                (.cmp .ne (.mod (.pow (.var "a") (.var "s")) (.var "N")) (.lit 1))))))
        (.and (.cmp .lt (.pow (.var "N") (.lit 2)) (.pow (.lit 2) (.var "m")))
          (.and (.cmp .le (.pow (.lit 2) (.var "m")) (.mul (.lit 2) (.pow (.var "N") (.lit 2))))
            (.cmp .lt (.var "N") (.pow (.lit 2) (.var "bits")))))))

/-- everything the block promises once `r` is the order. -/
def shCons : SProp' :=
  .and (.cmp .lt (.lit 0) (.var "m"))
    (.and
      (.and (.cmp .le (.lit 1) (.var "bits"))
        (.cmp .le (.mul (.lit 2) (.var "N")) (.pow (.lit 2) (.var "bits"))))
      (.and (.cmp .eq (.mod (.mul (.var "a") (.var "ainv")) (.var "N")) (.lit 1))
        (.and (.cmp .le (.add (.add (.var "m") (.mul (.lit 4) (.var "bits"))) (.lit 3))
                (.var "rec"))
          (.and (.cmp .le (.add (.add (.var "rec") (.var "m")) (.var "m")) (.var "dim"))
            (.cmp .ne (.mod (.var "a") (.var "N")) (.lit 1))))))

/-- **The pin.**  The two spellings above are the artifact's `requires`. -/
theorem shor_requires_split : shShorReq.requires = SProp'.imp shAnt shCons := rfl

/- and the block's binder prefix is the artifact's own `∀ r < N` (`CorpusShorRow.sh_binders`). -/

/-! # §3  Grounding — how the row's `Ctx` reads the seven program parameters

This is the same shape `shor_correct` already takes (`∀ z : ℂ, evalF … (c.withVar "r" z) … = …`);
the `s` fields are new only because the `Order` clause opens a second binder. -/

structure ShorGrounding (de : DefEnv) (F : Nat) (c : Ctx)
    (m bits N aa ainv rec dim : Nat) : Prop where
  gm    : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "m")    = (m : ℂ)
  gbits : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "bits") = (bits : ℂ)
  gN    : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "N")    = (N : ℂ)
  ga    : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "a")    = (aa : ℂ)
  gainv : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "ainv") = (ainv : ℂ)
  grec  : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "rec")  = (rec : ℂ)
  gdim  : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "dim")  = (dim : ℂ)
  gr    : ∀ z : ℂ, SExpr.evalF de F (c.withVar "r" z) (SExpr.var "r")    = z
  -- At the bare `c`.  `underBinders` evaluates the binder's bound (`∀ r < N`) in the outer
  --   context, before `r` is pushed — so the `withVar` fields above cannot discharge it.
  gNbare : SExpr.evalF de F c (SExpr.var "N") = (N : ℂ)
  gaS   : ∀ z w : ℂ, SExpr.evalF de F ((c.withVar "r" z).withVar "s" w) (SExpr.var "a") = (aa : ℂ)
  gNS   : ∀ z w : ℂ, SExpr.evalF de F ((c.withVar "r" z).withVar "s" w) (SExpr.var "N") = (N : ℂ)
  gsS   : ∀ z w : ℂ, SExpr.evalF de F ((c.withVar "r" z).withVar "s" w) (SExpr.var "s") = w

/-! # §4  The decode -/

/-- **The consequent, read back as ℕ facts.** -/
theorem shCons_decode (de : DefEnv) (F : Nat) (c : Ctx) (m bits N aa ainv rec dim : Nat)
    (G : ShorGrounding de F c m bits N aa ainv rec dim) (hN0 : 0 < N) (z : ℂ)
    (h : SProp'.holds de F (c.withVar "r" z) shCons) :
    0 < m ∧ 1 ≤ bits ∧ 2 * N ≤ 2 ^ bits ∧ (aa * ainv) % N = 1
      ∧ m + 4 * bits + 3 ≤ rec ∧ rec + m + m ≤ dim ∧ aa % N ≠ 1 := by
  obtain ⟨hm, ⟨hb, h2N⟩, hinv, hrec, hdim, hane⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_holds de F _ _ _ 0 m (evalF_lit_any _ _ _ _) (G.gm z) hm
  · exact le_of_holds de F _ _ _ 1 bits (evalF_lit_any _ _ _ _) (G.gbits z) hb
  · exact le_of_holds de F _ _ _ (2 * N) (2 ^ bits)
      (evalF_mul_nat _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) (G.gN z))
      (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) (G.gbits z)) h2N
  · exact eq_of_holds de F _ _ _ ((aa * ainv) % N) 1
      (valN_mod _ _ _ _ _ (aa * ainv) N
        (evalF_mul_nat _ _ _ _ _ aa ainv (G.ga z) (G.gainv z)) (G.gN z) hN0)
      (evalF_lit_any _ _ _ _) hinv
  · exact le_of_holds de F _ _ _ (m + 4 * bits + 3) rec
      (evalF_add_nat _ _ _ _ _ (m + 4 * bits) 3
        (evalF_add_nat _ _ _ _ _ m (4 * bits) (G.gm z)
          (evalF_mul_nat _ _ _ _ _ 4 bits (evalF_lit_any _ _ _ _) (G.gbits z)))
        (evalF_lit_any _ _ _ _))
      (G.grec z) hrec
  · exact le_of_holds de F _ _ _ (rec + m + m) dim
      (evalF_add_nat _ _ _ _ _ (rec + m) m
        (evalF_add_nat _ _ _ _ _ rec m (G.grec z) (G.gm z)) (G.gm z))
      (G.gdim z) hdim
  · exact ne_of_holds de F _ _ _ (aa % N) 1
      (valN_mod _ _ _ _ _ aa N (G.ga z) (G.gN z) hN0) (evalF_lit_any _ _ _ _) hane

/-- **The consequent, built from ℕ facts**: the converse of `shCons_decode`. -/
theorem shCons_holds (de : DefEnv) (F : Nat) (c : Ctx) (m bits N aa ainv rec dim : Nat)
    (G : ShorGrounding de F c m bits N aa ainv rec dim) (hN0 : 0 < N) (z : ℂ)
    (hm : 0 < m) (hb : 1 ≤ bits) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim) (hane : aa % N ≠ 1) :
    SProp'.holds de F (c.withVar "r" z) shCons := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact holds_lt de F _ _ _ 0 m (evalF_lit_any _ _ _ _) (G.gm z) hm
  · exact holds_le de F _ _ _ 1 bits (evalF_lit_any _ _ _ _) (G.gbits z) hb
  · exact holds_le de F _ _ _ (2 * N) (2 ^ bits)
      (evalF_mul_nat _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) (G.gN z))
      (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) (G.gbits z)) h2N
  · exact holds_eq de F _ _ _ ((aa * ainv) % N) 1
      (valN_mod _ _ _ _ _ (aa * ainv) N
        (evalF_mul_nat _ _ _ _ _ aa ainv (G.ga z) (G.gainv z)) (G.gN z) hN0)
      (evalF_lit_any _ _ _ _) hinv
  · exact holds_le de F _ _ _ (m + 4 * bits + 3) rec
      (evalF_add_nat _ _ _ _ _ (m + 4 * bits) 3
        (evalF_add_nat _ _ _ _ _ m (4 * bits) (G.gm z)
          (evalF_mul_nat _ _ _ _ _ 4 bits (evalF_lit_any _ _ _ _) (G.gbits z)))
        (evalF_lit_any _ _ _ _))
      (G.grec z) hrec
  · exact holds_le de F _ _ _ (rec + m + m) dim
      (evalF_add_nat _ _ _ _ _ (rec + m) m
        (evalF_add_nat _ _ _ _ _ rec m (G.grec z) (G.gm z)) (G.gm z))
      (G.gdim z) hdim
  · exact holds_ne de F _ _ _ (aa % N) 1
      (valN_mod _ _ _ _ _ aa N (G.ga z) (G.gN z) hN0) (evalF_lit_any _ _ _ _) hane

/-- **The antecedent, built from the order.**  These ℕ hypotheses are `BasicSetting`
    read in the obvious way; supplying them is what "`r` is the order of `a` mod `N`" means. -/
theorem shAnt_holds (de : DefEnv) (F : Nat) (c : Ctx) (m bits N aa ainv rec dim r : Nat)
    (G : ShorGrounding de F c m bits N aa ainv rec dim)
    (ha0 : 0 < aa) (haN : aa < N)
    (hr0 : 0 < r) (hord : aa ^ r % N = 1)
    (hmin : ∀ s, 0 < s → s < r → aa ^ s % N ≠ 1)
    (hsq : N ^ 2 < 2 ^ m) (hsq2 : 2 ^ m ≤ 2 * N ^ 2) (hNb : N < 2 ^ bits) :
    SProp'.holds de F (c.withVar "r" ((r : Nat) : ℂ)) shAnt := by
  have hN0 : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) haN
  refine ⟨?_, ?_, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · exact holds_lt de F _ _ _ 0 aa (evalF_lit_any _ _ _ _) (G.ga _) ha0
  · exact holds_lt de F _ _ _ aa N (G.ga _) (G.gN _) haN
  · exact holds_lt de F _ _ _ 0 r (evalF_lit_any _ _ _ _) (G.gr _) hr0
  · exact holds_eq de F _ _ _ (aa ^ r % N) 1
      (valN_mod _ _ _ _ _ (aa ^ r) N
        (valN_pow _ _ _ _ _ aa r (G.ga _) (G.gr _)) (G.gN _) hN0)
      (evalF_lit_any _ _ _ _) hord
  · show ∀ k : Nat, k < toN (SExpr.evalF de F (c.withVar "r" ((r : Nat) : ℂ)) (SExpr.var "r")) → _
    intro k hk
    rw [valN_toN (G.gr ((r : Nat) : ℂ))] at hk
    intro hs0
    have hks : 0 < k := lt_of_holds de F _ _ _ 0 k (evalF_lit_any _ _ _ _) (G.gsS _ _) hs0
    exact holds_ne de F _ _ _ (aa ^ k % N) 1
      (valN_mod _ _ _ _ _ (aa ^ k) N
        (valN_pow _ _ _ _ _ aa k (G.gaS _ _) (G.gsS _ _)) (G.gNS _ _) hN0)
      (evalF_lit_any _ _ _ _) (hmin k hks hk)
  · exact holds_lt de F _ _ _ (N ^ 2) (2 ^ m)
      (valN_pow _ _ _ _ _ N 2 (G.gN _) (evalF_lit_any _ _ _ _))
      (valN_pow _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _) (G.gm _)) hsq
  · exact holds_le de F _ _ _ (2 ^ m) (2 * N ^ 2)
      (valN_pow _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _) (G.gm _))
      (evalF_mul_nat _ _ _ _ _ 2 (N ^ 2) (evalF_lit_any _ _ _ _)
        (valN_pow _ _ _ _ _ N 2 (G.gN _) (evalF_lit_any _ _ _ _))) hsq2
  · exact holds_lt de F _ _ _ N (2 ^ bits) (G.gN _)
      (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) (G.gbits _)) hNb

/-- **The parsed `requires` yields every hypothesis `shor_correct` asks for.**

    `1 < N` is among them and it comes from the antecedent (`0 < a ∧ a < N`), not the
    consequent — see this file's header. -/
theorem shor_pre_gives (de : DefEnv) (F : Nat) (c : Ctx)
    (m bits N aa ainv rec dim r : Nat)
    (G : ShorGrounding de F c m bits N aa ainv rec dim)
    (hrN : r < N)
    (ha0 : 0 < aa) (haN : aa < N)
    (hr0 : 0 < r) (hord : aa ^ r % N = 1)
    (hmin : ∀ s, 0 < s → s < r → aa ^ s % N ≠ 1)
    (hsq : N ^ 2 < 2 ^ m) (hsq2 : 2 ^ m ≤ 2 * N ^ 2) (hNb : N < 2 ^ bits)
    (hpre : shShorReq.pre de F c) :
    1 < N ∧ 0 < m ∧ 1 ≤ bits ∧ 2 * N ≤ 2 ^ bits ∧ (aa * ainv) % N = 1
      ∧ m + 4 * bits + 3 ≤ rec ∧ rec + m + m ≤ dim ∧ aa % N ≠ 1 := by
  have hN1 : 1 < N := Nat.lt_of_le_of_lt ha0 haN
  have hN0 : 0 < N := Nat.lt_trans Nat.zero_lt_one hN1
  have hbd : (r : Nat) < toN (SExpr.evalF de F c (SExpr.var "N")) := by
    rw [valN_toN G.gNbare]; exact hrN
  have himp := hpre (r : Nat) hbd
  rw [shor_requires_split] at himp
  have hcons := himp (shAnt_holds de F c m bits N aa ainv rec dim r G
    ha0 haN hr0 hord hmin hsq hsq2 hNb)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    shCons_decode de F c m bits N aa ainv rec dim G hN0 _ hcons
  exact ⟨hN1, h1, h2, h3, h4, h5, h6, h7⟩


/-! # §5  Anti-vacuity — is `hpre` actually carrying anything?

The self-test this repository owes every "reads the parse" theorem is:
**delete the `.prog` hypothesis and try to reprove the conclusion.**  Four of `shor_pre_gives`'s
eight conjuncts survive that deletion and four do not, and it matters which:

* Derivable from the order hypotheses alone — `1 < N` (from `0 < a < N`), `0 < m` (else `2^m = 1`
  forces `N = 0` against `N^2 < 2^m`), `1 ≤ bits` (same argument on `N < 2^bits`).
* **Not derivable, hence carried by the parse** — `2·N ≤ 2^bits` (the antecedent gives only
  `N < 2^bits`, i.e. `N+1 ≤ 2^bits`), `(a·ainv) % N = 1` (`ainv` is unconstrained by the
  antecedent), `m + 4·bits + 3 ≤ rec`, `rec + m + m ≤ dim`, and `a % N ≠ 1`.

§5a exhibits one assignment satisfying every order/sizing hypothesis while `(a·ainv) % N = 1` is
false — so the conclusion is not a theorem of the hypotheses minus `hpre`, and `shShorReq.pre` is
load-bearing rather than decorative. -/

/-- **`hpre` is load-bearing.**  At `a = 2, N = 3, r = 2` (2 really is the order of 2 mod 3),
    `m = 4`, `bits = 3` every antecedent conjunct of `shAnt` holds, yet `ainv = 0` makes the
    consequent's `(a·ainv) % N = 1` false.  So `shor_pre_gives` cannot be reproved with `hpre`
    deleted. -/
theorem shor_pre_is_load_bearing :
    ∃ m bits N aa ainv r : Nat,
      (0 < aa ∧ aa < N)
      ∧ (0 < r ∧ aa ^ r % N = 1 ∧ ∀ s, 0 < s → s < r → aa ^ s % N ≠ 1)
      ∧ (N ^ 2 < 2 ^ m ∧ 2 ^ m ≤ 2 * N ^ 2 ∧ N < 2 ^ bits)
      ∧ (aa * ainv) % N ≠ 1 := by
  refine ⟨4, 3, 3, 2, 0, 2, ⟨by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, ?_⟩,
          ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  intro s hs0 hs2
  interval_cases s
  · decide

/-- …and the three that do survive the deletion are named, so no reader mistakes the
    strength of the theorem above. -/
theorem shor_pre_not_needed_for_these (m bits N aa : Nat)
    (ha0 : 0 < aa) (haN : aa < N)
    (hsq : N ^ 2 < 2 ^ m) (hNb : N < 2 ^ bits) :
    1 < N ∧ 0 < m ∧ 1 ≤ bits := by
  have hN1 : 1 < N := Nat.lt_of_le_of_lt ha0 haN
  refine ⟨hN1, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · exfalso; subst hm; simp at hsq; nlinarith
    · exact hm
  · rcases Nat.eq_zero_or_pos bits with hb | hb
    · exfalso; subst hb; simp at hNb; omega
    · exact hb

#print axioms shor_requires_split
#print axioms shCons_decode
#print axioms shAnt_holds
#print axioms shor_pre_gives
#print axioms shor_pre_is_load_bearing


/-! # §6  The row, with the artifact's own `requires` as its hypothesis

`RowClose.shor_correct` is unchanged and still does all the work; this is the same conclusion
reached from `shShorReq.pre` instead of from six ℕ restatements of it.  What a reviewer must now
check by eye drops from six `requires` conjuncts to zero: the `.prog` text is the hypothesis.

`hR` (the `rev` define's value) and `hRv` stay hypotheses — they are `Ctx`-evaluation facts about
a `define`, not conjuncts of `requires`, and `RowClose.shor_hRv_from_the_rows_own_binder` already
derives the second from the first at the corpus's own `shDefs`. -/

theorem shor_correct_from_the_parsed_requires
    (de : DefEnv) (Fs : Nat) (c : Ctx)
    (dim m bits N aa ainv rec R F : Nat) (C : BaseCom dim)
    (G : ShorGrounding de Fs c m bits N aa ainv rec dim)
    -- the order, i.e. the artifact's own `BasicSetting(a, r, N, m, bits)` antecedent
    (r : Nat) (hrN : r < N) (ha0 : 0 < aa) (haN : aa < N)
    (hr0 : 0 < r) (hord : aa ^ r % N = 1)
    (hmin : ∀ s, 0 < s → s < r → aa ^ s % N ≠ 1)
    (hsq : N ^ 2 < 2 ^ m) (hsq2 : 2 ^ m ≤ 2 * N ^ 2) (hNb : N < 2 ^ bits)
    -- The parsed `requires` — the whole precondition, read from `Shor.prog`
    (hpre : shShorReq.pre de Fs c)
    (hRv : R = revN bits 1)
    (hR : ∀ z : ℂ, toN (SExpr.evalF de Fs (c.withVar "r" z)
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    specTriple shShorReq de Fs c dim C := by
  obtain ⟨hN1, _hm0, hbits, h2N, hinv, hrec, hdim, _hane⟩ :=
    shor_pre_gives de Fs c m bits N aa ainv rec dim r G hrN ha0 haN hr0 hord hmin hsq hsq2 hNb hpre
  exact WireA.shor_correct de Fs c dim m bits N aa ainv rec R F C hbits hrec hdim hN1 h2N hinv hRv
    (fun z => G.gm z)
    (fun z => evalF_add_nat de Fs _ _ _ m bits (G.gm z) (G.gbits z))
    (fun z => G.gdim z)
    (fun z => evalF_add_nat de Fs _ _ _ (m + 4 * bits) 3
      (evalF_add_nat de Fs _ _ _ m (4 * bits) (G.gm z)
        (evalF_mul_nat de Fs _ _ _ 4 bits (evalF_lit_any _ _ _ _) (G.gbits z)))
      (evalF_lit_any _ _ _ _))
    (fun z => evalF_add_nat de Fs _ _ _ rec m (G.grec z) (G.gm z))
    hR hC

#print axioms shor_correct_from_the_parsed_requires


/-! # §7  The `outcomes` guard, and a control that shows it removes a `j`

`specOutcomesOf` applies `underBinders` to the block's `∀ r < N` independently of the one
`SpecBlock.pre` applies, and `pre`'s consequent never mentions `r`.  Unguarded, the parsed
obligation would be

    ∀ j < N .  Pr[ ofPost(a, N, rev(m, ·), m) = j ]  ≥  4/(π²·invFact N)

— the Born bound at every `j`, not just at the order.  `ofPost` returns `0` or a genuine order, so
at any `j` it never returns the probability is exactly `0` while the bound is strictly positive:
that column would be false, not merely strong.  This is the binder-distribution issue `ProgramRow`
§11 addresses for `requires`.

So `specOutcomesOf` reads `SProp'.holds … b.requires.guard → …`.  The guard is the requires'
antecedent, not the requires: `BasicSetting` is the antecedent (`ProgramRow` §11), so at a
non-order `j` the implication `BasicSetting → …` is vacuously true and guarding on it would admit
every `j`.
`SProp'.guard` takes `.imp l _ ↦ l`.

§7b exhibits a `j` the guard removes. -/

/-- **The guard is the artifact's own `BasicSetting`** — by `rfl`, against the parse. -/
theorem shor_guard_is_shAnt : shShorReq.requires.guard = shAnt := rfl

/-- **§7b the control — the guard removes a `j` the old column demanded the bound at.**
    At any `j` that is not an exponent with `a^j ≡ 1 (mod N)`, the guard fails, so the guarded
    column claims nothing there — while the unguarded column demanded a strictly positive Born
    bound.  ⇒ the two readings differ, which is the only thing that shows the repair is real. -/
theorem shor_guard_excludes_a_non_order (de : DefEnv) (F : Nat) (c : Ctx)
    (m bits N aa ainv rec dim j : Nat)
    (G : ShorGrounding de F c m bits N aa ainv rec dim) (hN0 : 0 < N)
    (hj : aa ^ j % N ≠ 1) :
    ¬ SProp'.holds de F (c.withVar "r" ((j : Nat) : ℂ)) shShorReq.requires.guard := by
  rw [shor_guard_is_shAnt]
  intro h
  obtain ⟨-, -, ⟨-, hord, -⟩, -⟩ := h
  exact hj (eq_of_holds de F _ _ _ (aa ^ j % N) 1
    (valN_mod _ _ _ _ _ (aa ^ j) N
      (valN_pow _ _ _ _ _ aa j (G.ga _) (G.gr _)) (G.gN _) hN0)
    (evalF_lit_any _ _ _ _) hord)

/-- …and that hypothesis is met at the block's own smallest legal setting (`a = 2`, `N = 3`,
    whose order is `2`): `j = 1` is `< N` and `2^1 % 3 = 2 ≠ 1`.  So the excluded set is non-empty
    and the control above is not about a vacuous case. -/
theorem shor_guard_excludes_something_at_the_smallest_legal_setting :
    (1 : Nat) < 3 ∧ (2 : Nat) ^ 1 % 3 ≠ 1 ∧ (2 : Nat) ^ 2 % 3 = 1 := by decide

#print axioms shor_guard_is_shAnt
#print axioms shor_guard_excludes_a_non_order
#print axioms shor_guard_excludes_something_at_the_smallest_legal_setting


/-! # §8  The `outcomes` row, reduced to one hypothesis

§7's guard is `shAnt`, and `shAnt` decoded is `BasicSettingRelaxed` — the exact predicate the
tree's unconditional Shor bound is stated over.  So the artifact's `outcomes` line follows from
`Shor_correct_var_relaxed` plus a state correspondence, and nothing else. -/

open FormalRV.Arithmetic (BasicSettingRelaxed Shor_correct_var_relaxed_invFact)
open FormalRV.SQIRPort (Order ModMulImpl uc_well_typed probability_of_success invFact
  cf_aux cf_aux_terminate cf_aux_succ_pos ContinuedFraction
  OF_post_step OF_post' OF_post r_found modexp)

/-- **The guard, decoded — it is `BasicSettingRelaxed`.**

Conjunct for conjunct this is the artifact's `BasicSetting(a, r, N, m, bits)` and Lean's
`BasicSettingRelaxed a r N m bits`; `Order` matches too (`0 < r ∧ a^r%N = 1 ∧ ∀ s < r . 0 < s →
a^s%N ≠ 1`).  NOT `BasicSetting`: that one additionally demands `2^n ≤ 2*N`, which its own
`Relaxed` sibling records as unused and which this artifact deliberately does not state. -/
theorem shAnt_decode (de : DefEnv) (F : Nat) (c : Ctx)
    (m bits N aa ainv rec dim j : Nat)
    (G : ShorGrounding de F c m bits N aa ainv rec dim) (hN0 : 0 < N)
    (h : SProp'.holds de F (c.withVar "r" ((j : Nat) : ℂ)) shAnt) :
    BasicSettingRelaxed aa j N m bits := by
  obtain ⟨ha0, haN, ⟨hr0, hord, hmin⟩, hsq, hsq2, hNb⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact lt_of_holds de F _ _ _ 0 aa (evalF_lit_any _ _ _ _) (G.ga _) ha0
  · exact lt_of_holds de F _ _ _ aa N (G.ga _) (G.gN _) haN
  · exact lt_of_holds de F _ _ _ 0 j (evalF_lit_any _ _ _ _) (G.gr _) hr0
  · exact eq_of_holds de F _ _ _ (aa ^ j % N) 1
      (valN_mod _ _ _ _ _ (aa ^ j) N
        (valN_pow _ _ _ _ _ aa j (G.ga _) (G.gr _)) (G.gN _) hN0)
      (evalF_lit_any _ _ _ _) hord
  · -- the minimality clause, out of the parsed `allLt`
    intro sv hs0 hsj
    have hb : sv < toN (SExpr.evalF de F (c.withVar "r" ((j : Nat) : ℂ)) (SExpr.var "r")) := by
      rw [valN_toN (G.gr ((j : Nat) : ℂ))]; exact hsj
    have hbody := hmin sv hb
      (holds_lt de F _ _ _ 0 sv (evalF_lit_any _ _ _ _) (G.gsS _ _) hs0)
    exact ne_of_holds de F _ _ _ (aa ^ sv % N) 1
      (valN_mod _ _ _ _ _ (aa ^ sv) N
        (valN_pow _ _ _ _ _ aa sv (G.gaS _ _) (G.gsS _ _)) (G.gNS _ _) hN0)
      (evalF_lit_any _ _ _ _) hbody
  · exact lt_of_holds de F _ _ _ (N ^ 2) (2 ^ m)
      (valN_pow _ _ _ _ _ N 2 (G.gN _) (evalF_lit_any _ _ _ _))
      (valN_pow _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _) (G.gm _)) hsq
  · exact le_of_holds de F _ _ _ (2 ^ m) (2 * N ^ 2)
      (valN_pow _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _) (G.gm _))
      (evalF_mul_nat _ _ _ _ _ 2 (N ^ 2) (evalF_lit_any _ _ _ _)
        (valN_pow _ _ _ _ _ N 2 (G.gN _) (evalF_lit_any _ _ _ _))) hsq2
  · exact lt_of_holds de F _ _ _ N (2 ^ bits) (G.gN _)
      (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) (G.gbits _)) hNb

/-- the artifact's `(ilog2 N)` is `Nat.log2 N`: `SExpr.evalF`'s `.ilog2` arm is `Nat.log 2`, and
    Mathlib's `Nat.log2_eq_log_two` joins the two spellings. -/
theorem ilog2_is_log2 (N : Nat) : (Nat.log 2 N : ℝ) = (Nat.log2 N : ℝ) := by
  rw [Nat.log2_eq_log_two]

/-! ## §10  The continued-fraction defines, pinned to the parse

The `outcomes` predicate is `rFound(o,m,r,a,N) = (ofPost(a,N,rev(m,o),m) = r)`, and `ofPost`
unfolds through `ofIter` / `cfStep` / `cfDen` / `modexpF` — five recursive `define`s that no Lean
theorem has ever touched (grep: documentation only).

These five pins are `rfl` against `shDefs`, so they are drift detectors: if the parser folds the
recursion differently than analysed, they go red here rather than silently proving something about
a hand-written twin.  They must land before any value lemma, for exactly that reason. -/

/-! ### §1  The five `_lookup` pins — write these first; each is one `rfl` against `shDefs`,
     and a failure here is the parser folding the recursion differently than analysed. -/

theorem sh_cfDen_lookup : shDefs.find? (fun p => p.1 == "cfDen") = some ("cfDen",
    { params := ["k","o","d","qp","qc"], second := [],
      body := SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.var "qc")
        (SExpr.iteCmp CmpOp.eq (.var "d") (.lit 0) (.var "qc")
          (SExpr.app "cfDen"
            [SExpr.sub (.var "k") (.lit 1), .var "d", SExpr.mod (.var "o") (.var "d"), .var "qc",
             SExpr.add (SExpr.mul (SExpr.fdiv (.var "o") (.var "d")) (.var "qc"))
             (.var "qp")])) }) :=
  rfl -- Gap-P1 if this is not `rfl`: the fold differs from the analysis and everything below moves

theorem sh_cfStep_lookup : shDefs.find? (fun p => p.1 == "cfStep") = some ("cfStep",
    { params := ["s","o","m"], second := [],
      body := SExpr.app "cfDen"
        [SExpr.add (.var "s") (.lit 1), .var "o", SExpr.pow (.lit 2) (.var "m"),
         .lit 1, .lit 0] }) := rfl

theorem sh_modexpF_lookup : shDefs.find? (fun p => p.1 == "modexpF") = some ("modexpF",
    { params := ["a","x","N"], second := [],
      body := SExpr.mod (SExpr.pow (.var "a") (.var "x")) (.var "N") }) := rfl

theorem sh_ofIter_lookup : shDefs.find? (fun p => p.1 == "ofIter") = some ("ofIter",
    { params := ["k","a","N","o","m"], second := [],
      body := SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
        (SExpr.iteCmp CmpOp.ne
          (SExpr.app "ofIter" [SExpr.sub (.var "k") (.lit 1), .var "a", .var "N", .var "o",
          .var "m"]) (.lit 0)
          (SExpr.app "ofIter" [SExpr.sub (.var "k") (.lit 1), .var "a", .var "N", .var "o",
            .var "m"])
          (SExpr.iteCmp CmpOp.eq
            (SExpr.app "modexpF"
              [.var "a",
               SExpr.app "cfStep" [SExpr.sub (.var "k") (.lit 1), .var "o", .var "m"], .var "N"])
            (.lit 1)
            (SExpr.app "cfStep" [SExpr.sub (.var "k") (.lit 1), .var "o", .var "m"])
            (.lit 0))) }) := rfl

theorem sh_ofPost_lookup : shDefs.find? (fun p => p.1 == "ofPost") = some ("ofPost",
    { params := ["a","N","o","m"], second := [],
      body := SExpr.app "ofIter"
        [SExpr.add (SExpr.mul (.lit 2) (.var "m")) (.lit 2),
         .var "a", .var "N", .var "o", .var "m"] }) := rfl

/-! ### §10a  The value chain — each `define` as a ℕ value, over the parsed body

Shape copied from `sh_revBits_value`
(`FormalRV/Audit/Textbook/Semantic/Composition/Proof/SwapRows.lean`): `evalF_app_any` to unfold the
parsed body at the pinned `_lookup`, then the `valN_*` eliminators to descend.  `modexpF` first — it
is the only one of the five with no recursion. -/

/-- `modexpF(a,x,N) = a^x % N`, at the parse. -/
theorem sh_modexpF_value (F : Nat) (c : Ctx) (Ae Xe Ne : SExpr) (aa x N : Nat)
    (ha : SExpr.evalF shDefs F c Ae = (aa : ℂ))
    (hx : SExpr.evalF shDefs F c Xe = (x : ℂ))
    (hn : SExpr.evalF shDefs F c Ne = (N : ℂ)) (hN : 0 < N) :
    SExpr.evalF shDefs (F + 1) c (SExpr.app "modexpF" [Ae, Xe, Ne])
      = ((aa ^ x % N : Nat) : ℂ) := by
  rw [evalF_app_any shDefs F c "modexpF" "modexpF" [Ae, Xe, Ne] _ sh_modexpF_lookup]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, ha, hx, hn]
  refine valN_mod shDefs F _ _ _ (aa ^ x) N ?_ (valN_var _ _ _ _ _ rfl) hN
  exact valN_pow shDefs F _ _ _ aa x (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)

/-- unfold one `cfDen` application against the pinned parse. -/
theorem sh_cfDen_unfold (F : Nat) (c : Ctx) (Ke Oe De QPe QCe : SExpr) :
    SExpr.evalF shDefs (F + 1) c (SExpr.app "cfDen" [Ke, Oe, De, QPe, QCe])
      = SExpr.evalF shDefs F
          { c with vars := (["k","o","d","qp","qc"].zip
              ([Ke, Oe, De, QPe, QCe].map (fun a => SExpr.evalF shDefs F c a))) ++ c.vars }
          (SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.var "qc")
            (SExpr.iteCmp CmpOp.eq (.var "d") (.lit 0) (.var "qc")
              (SExpr.app "cfDen"
                [SExpr.sub (.var "k") (.lit 1), .var "d", SExpr.mod (.var "o") (.var "d"),
                 .var "qc",
                 SExpr.add (SExpr.mul (SExpr.fdiv (.var "o") (.var "d")) (.var "qc"))
                   (.var "qp")]))) :=
  evalF_app_any shDefs F c "cfDen" "cfDen" [Ke, Oe, De, QPe, QCe] _ sh_cfDen_lookup

/-- **`cfDen` at the parse *is* SQIR's `cf_aux` denominator.**

Stated against `FormalRV.SQIRPort`'s own `cf_aux` — not against a ℕ transcription of the
`.prog`.  A transcription would be a Lean restatement of the artifact, and a theorem relating two
things I wrote would say nothing about what the file parses to.  Going straight to `cf_aux` keeps
the obligation anchored to the parse on one side and to the shipped proof on the other.

`pp`/`pc` are universally quantified because the `.2` (denominator) recursion never reads them —
which is exactly why the artifact can carry only the `q` pair while SQIR carries both. -/
theorem sh_cfDen_value :
    ∀ (k F o d qp qc pp pc : Nat) (c : Ctx) (Ke Oe De QPe QCe : SExpr),
      (∀ f, SExpr.evalF shDefs f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Oe = (o : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c De = (d : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c QPe = (qp : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c QCe = (qc : ℂ)) →
      SExpr.evalF shDefs (F + (k + 1)) c (SExpr.app "cfDen" [Ke, Oe, De, QPe, QCe])
        = (((cf_aux k o d pp pc qp qc).2 : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F o d qp qc pp pc c Ke Oe De QPe QCe hK hO hD hQP hQC
      have hf : F + (0 + 1) = F + 1 := by omega
      rw [hf, sh_cfDen_unfold F c Ke Oe De QPe QCe]
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
        hK F, hO F, hD F, hQP F, hQC F]
      refine valN_iteCmp_eq shDefs F _ _ _ _ _ 0 0 qc
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact valN_var _ _ _ _ _ rfl
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F o d qp qc pp pc c Ke Oe De QPe QCe hK hO hD hQP hQC
      have hf : F + (K + 1 + 1) = (F + (K + 1)) + 1 := by omega
      set G := F + (K + 1) with hG
      rw [hf, sh_cfDen_unfold G c Ke Oe De QPe QCe]
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
        hK G, hO G, hD G, hQP G, hQC G]
      set c' : Ctx := { c with vars := [("k", ((K + 1 : Nat) : ℂ)), ("o", ((o : Nat) : ℂ)),
        ("d", ((d : Nat) : ℂ)), ("qp", ((qp : Nat) : ℂ)), ("qc", ((qc : Nat) : ℂ))] ++ c.vars }
        with hc'
      refine valN_iteCmp_eq shDefs G _ _ _ _ _ (K + 1) 0 _
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) (fun h => absurd h (by omega)) ?_
      intro _
      -- inner test: `d = 0`?
      refine valN_iteCmp_eq shDefs G _ _ _ _ _ d 0 _
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro hd0
        subst hd0
        rw [cf_aux_terminate]
        exact valN_var _ _ _ _ _ rfl
      · intro hdne
        have hdpos : 0 < d := Nat.pos_of_ne_zero hdne
        rw [cf_aux_succ_pos K o d pp pc qp qc hdpos]
        have hvo : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "o") = ((o : Nat) : ℂ) :=
          fun f => valN_var _ _ _ _ _ rfl
        have hvd : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "d") = ((d : Nat) : ℂ) :=
          fun f => valN_var _ _ _ _ _ rfl
        have hvqp : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "qp") = ((qp : Nat) : ℂ) :=
          fun f => valN_var _ _ _ _ _ rfl
        have hvqc : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "qc") = ((qc : Nat) : ℂ) :=
          fun f => valN_var _ _ _ _ _ rfl
        have hvk : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "k") = ((K + 1 : Nat) : ℂ) :=
          fun f => valN_var _ _ _ _ _ rfl
        have hpred : ∀ f, SExpr.evalF shDefs f c' (SExpr.sub (.var "k") (.lit 1))
            = ((K : Nat) : ℂ) := by
          intro f
          have h := valN_sub shDefs f c' (.var "k") (.lit 1) (K + 1) 1 (hvk f)
            (evalF_lit_any _ _ _ _) (by omega)
          simpa using h
        have hmod : ∀ f, SExpr.evalF shDefs f c' (SExpr.mod (.var "o") (.var "d"))
            = ((o % d : Nat) : ℂ) :=
          fun f => valN_mod shDefs f c' _ _ o d (hvo f) (hvd f) hdpos
        have hacc : ∀ f, SExpr.evalF shDefs f c'
            (SExpr.add (SExpr.mul (SExpr.fdiv (.var "o") (.var "d")) (.var "qc")) (.var "qp"))
            = (((o / d) * qc + qp : Nat) : ℂ) := by
          intro f
          exact evalF_add_nat shDefs f c' _ _ ((o / d) * qc) qp
            (evalF_mul_nat shDefs f c' _ _ (o / d) qc
              (valN_fdiv shDefs f c' _ _ o d (hvo f) (hvd f) hdpos) (hvqc f)) (hvqp f)
        -- Argument order: `ih` takes `F o d qp qc pp pc`, and the Euclidean step sends
        --   `(o, d) ↦ (d, o % d)`, `(qp, qc) ↦ (qc, (o/d)·qc + qp)`, `(pp, pc) ↦ (pc, …)`.
        -- Fuel: `ih` concludes at `?F + (K+1)`, and the goal sits at `G = F + (K+1)`, so the
        --   induction hypothesis is applied at `F` — not at `G`, which would ask for one more.
        exact ih F d (o % d) qc ((o / d) * qc + qp) pc ((o / d) * pc + pp) c' _ _ _ _ _
          hpred hvd hmod hvqc hacc

/-- **`cfStep` at the parse *is* SQIR's `OF_post_step`.**

`ContinuedFraction step o m = cf_aux (step+1) o m 0 1 1 0`, so this is `sh_cfDen_value` at the
artifact's own seeds — depth `s+1`, modulus `2^m`, `q_prev = 1`, `q_curr = 0`.  The artifact and
SQIR seed the recursion identically; that is what makes the instantiation exact rather than
approximate. -/
theorem sh_cfStep_value (F : Nat) (c : Ctx) (Se Oe Me : SExpr) (s o m : Nat)
    (hs : ∀ f, SExpr.evalF shDefs f c Se = (s : ℂ))
    (ho : ∀ f, SExpr.evalF shDefs f c Oe = (o : ℂ))
    (hm : ∀ f, SExpr.evalF shDefs f c Me = (m : ℂ)) :
    SExpr.evalF shDefs ((F + (s + 2)) + 1) c (SExpr.app "cfStep" [Se, Oe, Me])
      = ((OF_post_step s o m : Nat) : ℂ) := by
  rw [evalF_app_any shDefs (F + (s + 2)) c "cfStep" "cfStep" [Se, Oe, Me] _ sh_cfStep_lookup]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    hs (F + (s + 2)), ho (F + (s + 2)), hm (F + (s + 2))]
  set c' : Ctx := { c with vars := [("s", ((s : Nat) : ℂ)), ("o", ((o : Nat) : ℂ)),
    ("m", ((m : Nat) : ℂ))] ++ c.vars } with hc'
  have hvs : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "s") = ((s : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvo : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "o") = ((o : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvm : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "m") = ((m : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hsucc : ∀ f, SExpr.evalF shDefs f c' (SExpr.add (.var "s") (.lit 1))
      = (((s + 1 : Nat)) : ℂ) :=
    fun f => evalF_add_nat shDefs f c' _ _ s 1 (hvs f) (evalF_lit_any _ _ _ _)
  have hpow : ∀ f, SExpr.evalF shDefs f c' (SExpr.pow (.lit 2) (.var "m"))
      = (((2 ^ m : Nat)) : ℂ) :=
    fun f => valN_pow shDefs f c' _ _ 2 m (evalF_lit_any _ _ _ _) (hvm f)
  show SExpr.evalF shDefs (F + (s + 2)) c' _ = _
  rw [show OF_post_step s o m = (cf_aux (s + 1) o (2 ^ m) 0 1 1 0).2 from rfl]
  exact sh_cfDen_value (s + 1) F o (2 ^ m) 1 0 0 1 c' _ _ _ _ _
    hsucc hvo hpow (fun f => evalF_lit_any _ _ _ _) (fun f => evalF_lit_any _ _ _ _)

/-- unfold one `ofIter` application against the pinned parse. -/
theorem sh_ofIter_unfold (F : Nat) (c : Ctx) (Ke Ae Ne Oe Me : SExpr) :
    SExpr.evalF shDefs (F + 1) c (SExpr.app "ofIter" [Ke, Ae, Ne, Oe, Me])
      = SExpr.evalF shDefs F
          { c with vars := (["k","a","N","o","m"].zip
              ([Ke, Ae, Ne, Oe, Me].map (fun a => SExpr.evalF shDefs F c a))) ++ c.vars }
          (SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
            (SExpr.iteCmp CmpOp.ne
              (SExpr.app "ofIter"
                [SExpr.sub (.var "k") (.lit 1), .var "a", .var "N", .var "o", .var "m"])
              (.lit 0)
              (SExpr.app "ofIter"
                [SExpr.sub (.var "k") (.lit 1), .var "a", .var "N", .var "o", .var "m"])
              (SExpr.iteCmp CmpOp.eq
                (SExpr.app "modexpF"
                  [.var "a",
                   SExpr.app "cfStep" [SExpr.sub (.var "k") (.lit 1), .var "o", .var "m"],
                   .var "N"])
                (.lit 1)
                (SExpr.app "cfStep" [SExpr.sub (.var "k") (.lit 1), .var "o", .var "m"])
                (.lit 0)))) :=
  evalF_app_any shDefs F c "ofIter" "ofIter" [Ke, Ae, Ne, Oe, Me] _ sh_ofIter_lookup

/-- **`ofIter` at the parse *is* SQIR's `OF_post'`.**

The branches are swapped, deliberately.  The artifact tests `ofIter(k-1,…) ≠ 0` and returns the
previous value; SQIR's `OF_post'` tests `pre = 0` and takes the modexp branch.  Same function, dual
spelling — which is precisely why `valN_iteCmp_ne` had to exist before this could be stated at all.

Fuel `F + k + 4`, and every summand is load-bearing: one for this unfold, `k` for the recursion,
and the rest for the `cfStep` at depth `k-1` nested inside `modexpF`'s argument — `modexpF` spends
a fuel of its own before its arguments are evaluated, so the `+4` is not slack. -/
theorem sh_ofIter_value :
    ∀ (k F aa N o m : Nat) (c : Ctx) (Ke Ae Ne Oe Me : SExpr),
      (∀ f, SExpr.evalF shDefs f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Ae = (aa : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Ne = (N : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Oe = (o : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Me = (m : ℂ)) → 0 < N →
      SExpr.evalF shDefs (F + k + 4) c (SExpr.app "ofIter" [Ke, Ae, Ne, Oe, Me])
        = ((OF_post' k aa N o m : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F aa N o m c Ke Ae Ne Oe Me hK _ _ _ _ _
      have hf : F + 0 + 4 = (F + 3) + 1 := by omega
      rw [hf, sh_ofIter_unfold (F + 3) c Ke Ae Ne Oe Me]
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, hK (F + 3)]
      refine valN_iteCmp_eq shDefs (F + 3) _ _ _ _ _ 0 0 (OF_post' 0 aa N o m)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact evalF_lit_any _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F aa N o m c Ke Ae Ne Oe Me hK hA hN hO hM hNpos
      have hf : F + (K + 1) + 4 = (F + K + 4) + 1 := by omega
      set G := F + K + 4 with hG
      rw [hf, sh_ofIter_unfold G c Ke Ae Ne Oe Me]
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
        hK G, hA G, hN G, hO G, hM G]
      set c' : Ctx := { c with vars := [("k", ((K + 1 : Nat) : ℂ)), ("a", ((aa : Nat) : ℂ)),
        ("N", ((N : Nat) : ℂ)), ("o", ((o : Nat) : ℂ)), ("m", ((m : Nat) : ℂ))] ++ c.vars }
        with hc'
      have hva : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "a") = ((aa : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvN : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "N") = ((N : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvo : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "o") = ((o : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvm : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "m") = ((m : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvk : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "k") = ((K + 1 : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF shDefs f c' (SExpr.sub (.var "k") (.lit 1))
          = ((K : Nat) : ℂ) := by
        intro f
        have h := valN_sub shDefs f c' (.var "k") (.lit 1) (K + 1) 1 (hvk f)
          (evalF_lit_any _ _ _ _) (by omega)
        simpa using h
      -- the recursive call, at the same fuel the body was given
      have hrec : SExpr.evalF shDefs G c'
          (SExpr.app "ofIter"
            [SExpr.sub (.var "k") (.lit 1), .var "a", .var "N", .var "o", .var "m"])
          = ((OF_post' K aa N o m : Nat) : ℂ) :=
        ih F aa N o m c' _ _ _ _ _ hpred hva hvN hvo hvm hNpos
      -- the `cfStep` at depth `K`, one fuel below (inside `modexpF`'s argument)
      have hstep : SExpr.evalF shDefs (F + K + 3) c'
          (SExpr.app "cfStep" [SExpr.sub (.var "k") (.lit 1), .var "o", .var "m"])
          = ((OF_post_step K o m : Nat) : ℂ) := by
        have h := sh_cfStep_value F c' _ _ _ K o m hpred hvo hvm
        have hfe : (F + (K + 2)) + 1 = F + K + 3 := by omega
        rwa [hfe] at h
      refine valN_iteCmp_eq shDefs G _ _ _ _ _ (K + 1) 0 _
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) (fun h => absurd h (by omega)) ?_
      intro _
      refine valN_iteCmp_ne shDefs G _ _ _ _ _ (OF_post' K aa N o m) 0 _ hrec
        (evalF_lit_any _ _ _ _) ?_ ?_
      · -- artifact's then (`pre ≠ 0`) is SQIR's else
        intro hne
        rw [show OF_post' (K + 1) aa N o m = OF_post' K aa N o m by
          show (if OF_post' K aa N o m = 0 then _ else OF_post' K aa N o m) = _
          rw [ite_eq_right hne]]
        exact hrec
      · -- artifact's else (`pre = 0`) is SQIR's then: the modexp test
        intro heq
        rw [show OF_post' (K + 1) aa N o m
            = (if modexp aa (OF_post_step K o m) N = 1 then OF_post_step K o m else 0) by
          show (if OF_post' K aa N o m = 0 then _ else OF_post' K aa N o m) = _
          rw [ite_eq_left heq]]
        have hmod : SExpr.evalF shDefs G c'
            (SExpr.app "modexpF"
              [.var "a", SExpr.app "cfStep" [SExpr.sub (.var "k") (.lit 1), .var "o", .var "m"],
               .var "N"])
            = ((aa ^ (OF_post_step K o m) % N : Nat) : ℂ) := by
          have hfe : F + K + 4 = (F + K + 3) + 1 := by omega
          rw [hG, hfe]
          exact sh_modexpF_value (F + K + 3) c' _ _ _ aa (OF_post_step K o m) N
            (hva _) hstep (hvN _) hNpos
        refine valN_iteCmp_eq shDefs G _ _ _ _ _ (aa ^ (OF_post_step K o m) % N) 1 _
          hmod (evalF_lit_any _ _ _ _) ?_ ?_
        · intro hone
          rw [ite_eq_left (by simpa [modexp] using hone)]
          -- this `cfStep` sits at fuel `G`, not at the `G-1` where `modexpF` evaluated its
          --   argument.  Same expression, different fuel, so it needs its own instance.
          have hstepG : SExpr.evalF shDefs G c'
              (SExpr.app "cfStep" [SExpr.sub (.var "k") (.lit 1), .var "o", .var "m"])
              = ((OF_post_step K o m : Nat) : ℂ) := by
            have h := sh_cfStep_value (F + 1) c' _ _ _ K o m hpred hvo hvm
            have hfe : ((F + 1) + (K + 2)) + 1 = G := by omega
            rwa [hfe] at h
          exact hstepG
        · intro hnone
          rw [ite_eq_right (by simpa [modexp] using hnone)]
          exact evalF_lit_any _ _ _ _

/-- **`ofPost` at the parse *is* SQIR's `OF_post`.**  The artifact's iteration budget
`(2*m)+2` is SQIR's `2*m+2`, so this is `sh_ofIter_value` at the artifact's own depth. -/
theorem sh_ofPost_value (F : Nat) (c : Ctx) (Ae Ne Oe Me : SExpr) (aa N o m : Nat)
    -- At one fuel, not `∀ f`.  The `o` argument at the call site is itself an `app`
    -- (`rev(m, c[0,m))`), and an `app` evaluates only at the fuel its own depth demands — so a
    -- `∀ f` hypothesis here would be unsatisfiable by the very expression the artifact writes.
    (hA : SExpr.evalF shDefs (F + (2 * m + 2) + 4) c Ae = (aa : ℂ))
    (hN : SExpr.evalF shDefs (F + (2 * m + 2) + 4) c Ne = (N : ℂ))
    (hO : SExpr.evalF shDefs (F + (2 * m + 2) + 4) c Oe = (o : ℂ))
    (hM : SExpr.evalF shDefs (F + (2 * m + 2) + 4) c Me = (m : ℂ)) (hNpos : 0 < N) :
    SExpr.evalF shDefs ((F + (2 * m + 2) + 4) + 1) c (SExpr.app "ofPost" [Ae, Ne, Oe, Me])
      = ((OF_post aa N o m : Nat) : ℂ) := by
  rw [evalF_app_any shDefs (F + (2 * m + 2) + 4) c "ofPost" "ofPost" [Ae, Ne, Oe, Me] _
    sh_ofPost_lookup]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    hA, hN, hO, hM]
  set c' : Ctx := { c with vars := [("a", ((aa : Nat) : ℂ)), ("N", ((N : Nat) : ℂ)),
    ("o", ((o : Nat) : ℂ)), ("m", ((m : Nat) : ℂ))] ++ c.vars } with hc'
  have hva : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "a") = ((aa : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvN : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "N") = ((N : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvo : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "o") = ((o : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvm : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "m") = ((m : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hdepth : ∀ f, SExpr.evalF shDefs f c'
      (SExpr.add (SExpr.mul (.lit 2) (.var "m")) (.lit 2)) = (((2 * m + 2 : Nat)) : ℂ) :=
    fun f => evalF_add_nat shDefs f c' _ _ (2 * m) 2
      (evalF_mul_nat shDefs f c' _ _ 2 m (evalF_lit_any _ _ _ _) (hvm f)) (evalF_lit_any _ _ _ _)
  show SExpr.evalF shDefs (F + (2 * m + 2) + 4) c' _ = _
  rw [show OF_post aa N o m = OF_post' (2 * m + 2) aa N o m from rfl]
  exact sh_ofIter_value (2 * m + 2) F aa N o m c' _ _ _ _ _
    hdepth hva hvN hvo hvm hNpos

/-! ### §10b  The band read `c[0,m)` as A ℕ value

New shape.  DJ's and Grover's closed `outcomes` rows use `Outcomes.prCmp` — "this band equals
this value" — so their Born read never had to evaluate a `SExpr.bandRead` sitting inside an
expression.  Shor's row is `Outcomes.prPred`: the band read is an argument of `rFound`.  So the
`.bandRead` arm of `SExpr.evalF` needs a value lemma, and it had none. -/

/-- the LSB-first fold `SExpr.evalF`'s `.bandRead` arm performs, in closed form. -/
theorem foldl_testBit_eq_mod (v : Nat) : ∀ m : Nat,
    (List.range m).foldl (fun acc j => acc + (if Nat.testBit v j then 2 ^ j else 0)) 0
      = v % 2 ^ m := by
  intro m
  induction m with
  | zero =>
      show (0 : Nat) = v % 2 ^ 0
      rw [pow_zero, Nat.mod_one]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Nat.mod_pow_succ]
      rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with h | h
      · have hb : Nat.testBit v k = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp [h]
        simp only [hb, Bool.false_eq_true, ite_false, h]
        omega
      · have hb : Nat.testBit v k = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp [h]
        simp only [hb, ite_true, h]
        omega

/-- **`c[0,m)` reads the record value.**  Under `eventProb`'s own `regs := testBit v`, the
parsed band read evaluates to `v % 2^m` — the low `m` bits, which is exactly the record word. -/
theorem bandRead_of_testBit (de : DefEnv) (F : Nat) (c : Ctx) (m v : Nat) (Me : SExpr)
    (hM : SExpr.evalF de F c Me = (m : ℂ))
    (hregs : ∀ k, c.regs k = Nat.testBit v k) :
    SExpr.evalF de F c (SExpr.bandRead Space.c (.lit 0) Me (.lit 1))
      = ((v % 2 ^ m : Nat) : ℂ) := by
  simp only [SExpr.evalF, hM, toN_natCast, hregs]
  norm_num
  exact_mod_cast foldl_testBit_eq_mod v m

/-! ### §10c  The `outcomes` column itself, pinned

Every theorem about the row so far takes `pr` and `bound` as hypotheses
(`hout : shShorReq.outcomes = Outcomes.prPred pr CmpOp.ge bound`), so nothing yet says what is
being proved.  These two `def`s spell the artifact's own line and `sh_outcomes_pin` proves by `rfl`
that they are it — the same discipline `shor_requires_split` applies to `requires`. -/

/-- the artifact's predicate, macro-expanded: `rFound(c[0,m), m, r, a, N)`. -/
def shPred : SProp' :=
  .cmp .eq
    (.app "ofPost"
      [.var "a", .var "N",
       .app "rev" [.var "m", .bandRead Space.c (.lit 0) (.var "m") (.lit 1)],
       .var "m"])
    (.var "r")

/- the artifact's bound is `ShorSucceedsWithBoundedProbability.vanillaShorBound`:
    `4 / (pi^2 * (Σ k < ilog2(N) + 1 . (if (Π i < k + 1 . (i + 1)) ≤ N then 1 else 0)))`.
    The sum counts the `k ≤ ilog2 N` with `(k + 1)! ≤ N`: it is `invFact N`, the largest `k` with
    `k! ≤ N` (`ChainOutcomes.shBound_re`).
    `ilog2`, the integer floor log — writing `log2` here would be a different claim. -/

/-- **The pin.**  Change the `.prog`'s `outcomes` line and this `rfl` fails. -/
theorem sh_outcomes_pin :
    shShorReq.outcomes = Outcomes.prPred shPred CmpOp.ge vanillaShorBound := rfl

/-! ### §10d  The predicate, decoded — `rFound` at the parse *is* SQIR's `r_found` -/

/-- **The artifact's `outcomes` predicate, read back as an SQIR fact.**

`SProp'.holds` of the parsed `rFound(c[0,m), m, r, a, N)` holds exactly when SQIR's `OF_post`
recovers `r` from the bit-reversed record word.

The `rev` is the one deliberate difference between the artifact and SQIR (`r_found` takes the
outcome unreversed), and it is not a divergence: it is the endianness, the same `revN` that §1's
`modexpAcc_eq_pow_revN` puts in the exponent.  `x_SQIR = revN m o_prog`. -/
theorem rFound_decode (F : Nat) (c : Ctx) (m N aa r v : Nat)
    (hregs : ∀ k, c.regs k = Nat.testBit v k)
    (ha : ∀ f, SExpr.evalF shDefs f c (SExpr.var "a") = (aa : ℂ))
    (hNv : ∀ f, SExpr.evalF shDefs f c (SExpr.var "N") = (N : ℂ))
    (hm : ∀ f, SExpr.evalF shDefs f c (SExpr.var "m") = (m : ℂ))
    (hr : ∀ f, SExpr.evalF shDefs f c (SExpr.var "r") = (r : ℂ))
    (hNpos : 0 < N) :
    SProp'.holds shDefs ((F + (2 * m + 2) + 4) + 1) c shPred
      ↔ OF_post aa N (revN m (v % 2 ^ m)) m = r := by
  -- the `rev(m, c[0,m))` argument, at the fuel `ofPost` will evaluate it
  have hrev : SExpr.evalF shDefs (F + (2 * m + 2) + 4) c
      (SExpr.app "rev" [.var "m", .bandRead Space.c (.lit 0) (.var "m") (.lit 1)])
      = ((revN m (v % 2 ^ m) : Nat) : ℂ) := by
    have hfe : (F + m + 4) + (m + 2) = F + (2 * m + 2) + 4 := by omega
    rw [← hfe]
    exact sh_rev_value (F + m + 4) c _ _ m (v % 2 ^ m) (hm _)
      (bandRead_of_testBit shDefs ((F + m + 4) + (m + 1)) c m v (.var "m") (hm _) hregs)
  have hofpost : SExpr.evalF shDefs ((F + (2 * m + 2) + 4) + 1) c
      (SExpr.app "ofPost"
        [.var "a", .var "N",
         .app "rev" [.var "m", .bandRead Space.c (.lit 0) (.var "m") (.lit 1)], .var "m"])
      = ((OF_post aa N (revN m (v % 2 ^ m)) m : Nat) : ℂ) :=
    sh_ofPost_value F c _ _ _ _ aa N (revN m (v % 2 ^ m)) m (ha _) (hNv _) hrev (hm _) hNpos
  constructor
  · intro h
    exact eq_of_holds shDefs _ c _ _ _ r hofpost (hr _) h
  · intro h
    exact holds_eq shDefs _ c _ _ _ r hofpost (hr _) h

/-- **And hence it is SQIR's `r_found` indicator.**  `probability_of_success` weights each
outcome by `r_found`; `eventProb` filters by the predicate.  This is the joint between them. -/
theorem rFound_is_r_found (F : Nat) (c : Ctx) (m N aa r v : Nat)
    (hregs : ∀ k, c.regs k = Nat.testBit v k)
    (ha : ∀ f, SExpr.evalF shDefs f c (SExpr.var "a") = (aa : ℂ))
    (hNv : ∀ f, SExpr.evalF shDefs f c (SExpr.var "N") = (N : ℂ))
    (hm : ∀ f, SExpr.evalF shDefs f c (SExpr.var "m") = (m : ℂ))
    (hr : ∀ f, SExpr.evalF shDefs f c (SExpr.var "r") = (r : ℂ))
    (hNpos : 0 < N) :
    SProp'.holds shDefs ((F + (2 * m + 2) + 4) + 1) c shPred
      ↔ r_found (revN m (v % 2 ^ m)) m r aa N = 1 := by
  rw [rFound_decode F c m N aa r v hregs ha hNv hm hr hNpos]
  unfold r_found
  constructor
  · intro h; rw [ite_eq_left h]
  · intro h
    by_contra hne
    rw [ite_eq_right hne] at h
    exact absurd h (by norm_num)

/-! ## §9  The record base is forced by the parse, not assumed

`eventProb` reads the wire list `(range w).map (c.recBase + ·)`.  Nothing tied that to the
program's actual record wires `rec + m + i`, and `ShorGrounding` has no field for it.

It needs none: `blockCtx` feeds `Ctx.rbase` from the block's own `qWidth`, and `sh_qWidth` is a
`rfl` against `shShorReq` — whose `.prog` line is `program shor[q: rec + m, c: m]`.  So the base is
derived from the parse.  An assumed `recBase` would have been exactly the restatement this project
forbids; edit the `q:` width and `shor_blockCtx_recBase` goes red. -/

theorem withVar_recBase (c : Ctx) (s : String) (v : ℂ) :
    (c.withVar s v).recBase = c.recBase := rfl

-- A `shorGrounding_is_blind_to_the_record_base` helper was drafted here and deleted: it needs
-- `SExpr.evalF` to be congruent in `Ctx.rbase`, and no such congruence exists in the tree (the
-- field-by-field transfer fails for the same reason the whole-structure defeq does).  It was a
-- convenience with no consumer; the two theorems below carry the link on their own.

/-- Link 3. -/
theorem shor_blockCtx_recBase (de : DefEnv) (F : Nat) (dim m bits N aa ainv rec : Nat) :
    (blockCtx shShorReq de F dim (shorEnv m bits N aa ainv rec)).recBase = rec + m := by
  -- §1  the base is the block's own `qWidth`, evaluated at the block's own `vars`.
  --     `shShorReq` is an opaque `qparmspec_def` constant with no equation lemmas, so
  --     `sh_qWidth` must be handed to `simp` — it is the rewrite that makes the `match` reduce,
  --     and it is the drift detector: edit `program shor[q: …]` and this line goes red.
  have hqw : (blockCtx shShorReq de F dim (shorEnv m bits N aa ainv rec)).recBase
      = toN (SExpr.evalF de F
          { vars := ("dim", ((dim : Nat) : ℂ)) ::
              (shorEnv m bits N aa ainv rec).map (fun p => (p.1, ((p.2 : Nat) : ℂ))) }
          ((SExpr.var "rec").add (SExpr.var "m"))) := by
    simp [blockCtx, Ctx.recBase, sh_qWidth]
  rw [hqw]
  -- §2  the two leaves are the environment's own `rec` and `m`.
  --     `blockCtx` evaluates the width at the bare `{ vars := … }` ctx, not at itself; that is
  --     harmless because `Ctx.lookupVar` reads `vars` only (same observation as `djCtx_vars`).
  have hrec : ({ vars := ("dim", ((dim : Nat) : ℂ)) ::
        (shorEnv m bits N aa ainv rec).map (fun p => (p.1, ((p.2 : Nat) : ℂ))) } : Ctx).lookupVar
        "rec" = ((rec : Nat) : ℂ) := by
    simp [Ctx.lookupVar, shorEnv]
  have hm : ({ vars := ("dim", ((dim : Nat) : ℂ)) ::
        (shorEnv m bits N aa ainv rec).map (fun p => (p.1, ((p.2 : Nat) : ℂ))) } : Ctx).lookupVar
        "m" = ((m : Nat) : ℂ) := by
    simp [Ctx.lookupVar, shorEnv]
  simp only [SExpr.evalF, hrec, hm]
  -- §3  the one boundary, ℂ → ℤ → ℕ.  `Nat.cast`, deliberately: `toI_natCast`
  --     (`toI_natCast` in `FormalRV/QParamSpec/QParam/QParamExpr.lean`) is stated at
  --     `((n : ℕ) : ℂ)` and an `OfNat` literal would not match.
  rw [show ((rec : Nat) : ℂ) + ((m : Nat) : ℂ) = (((rec + m : Nat)) : ℂ) by push_cast; ring]
  simp only [toN, toI_natCast, Int.toNat_natCast]

/-- A cast environment is looked up as the environment is. -/
theorem find_map_cast (env : List (String × Nat)) (name : String) :
    ((List.find? (fun p : String × ℂ => p.1 == name)
        (env.map (fun p => (p.1, ((p.2 : Nat) : ℂ))))).map (·.2)).getD 0
      = ((((List.find? (fun p : String × Nat => p.1 == name) env).map (·.2)).getD 0 : Nat) :
      ℂ) := by
  induction env with
  | nil => simp
  | cons p env ih =>
    cases hp : (p.1 == name) with
    | true => simp [hp]
    | false => simpa [List.find?_cons, hp] using ih

/-- **The block's own context reads every name but `dim` as the environment binds it.** -/
theorem blockCtx_lookup (b : SpecBlock) (de : DefEnv) (F dim : Nat)
    (env : List (String × Nat)) (name : String) (h : name ≠ "dim") :
    (blockCtx b de F dim env).lookupVar name =
      ((((List.find? (fun p : String × Nat => p.1 == name) env).map (·.2)).getD 0 : Nat) : ℂ) := by
  have hd : (("dim" : String) == name) = false := beq_eq_false_iff_ne.mpr (fun e => h e.symm)
  simp only [Ctx.lookupVar, blockCtx, List.find?_cons, hd]
  exact find_map_cast env name

/-- the grounding at the same ctx — also a theorem, no hypotheses. -/
theorem shorGrounding_at_blockCtx (de : DefEnv) (F : Nat) (dim m bits N aa ainv rec : Nat) :
    ShorGrounding de F (blockCtx shShorReq de F dim (shorEnv m bits N aa ainv rec))
      m bits N aa ainv rec dim := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;>
    simp [SExpr.evalF, Ctx.lookupVar, Ctx.withVar, blockCtx, shorEnv]

/-- **The `outcomes` row of `Shor.prog`, discharged — modulo the state correspondence.**

Everything analytic is in: `Shor_correct_var_relaxed` is unconditional, and §8's `shAnt_decode`
turns the row's own guard into its `BasicSettingRelaxed` hypothesis.  What remains is `hstate`:
that the parsed row's event probability — a Born read of `c_eval C` against the block's `assumes`
— is Shor's `probability_of_success` for the same parameters.  That is precisely the
`nparH → controlled-modexp loop → qftInv → measurePhase` composition, and it is the only thing
between this artifact and a closed `outcomes` column.

`hbound` is mechanical, not mathematical: it says the parsed bound evaluates to the number `B`
the caller proves the event probability against.  For the row's own text, `vanillaShorBound`, that
number is `4 / (π² · invFact N)` (`ChainOutcomes.shBound_re`); it is left as a hypothesis here
because `SExpr.evalF`'s sum, product and transcendental arms are a separate reduction. -/
theorem vanillaShor_outcomes_row_of_bound
    (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (m bits N aa ainv rec : Nat)
    (G : ShorGrounding de F c m bits N aa ainv rec dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr) (B : ℝ)
    (hass : shShorReq.assumes = some pre)
    (hout : shShorReq.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hbound : ∀ j : Nat, (SExpr.evalF de F (c.withVar "r" ((j : Nat) : ℂ)) bound).re = B)
    -- The obligation, as a bound.  The guard is handed back to the caller: it is what
    --   carries `Order aa j N` (via `shAnt_decode`), and every route to this bound needs it.
    (hge : ∀ j : Nat, j < N →
      SProp'.holds de F (c.withVar "r" ((j : Nat) : ℂ)) shAnt →
      B ≤
        (eventProb de F (c.withVar "r" ((j : Nat) : ℂ)) dim
          (c_eval C (Assertion.toVec de F (c.withVar "r" ((j : Nat) : ℂ)) dim pre
            * (Assertion.toVec de F (c.withVar "r" ((j : Nat) : ℂ)) dim pre)ᴴ)) pr).re) :
    specOutcomesOf shShorReq de F c dim C := by
  simp only [specOutcomesOf, sh_binders, underBinders, hass, specOutcomes, hout,
    outcomesHolds, CmpOp.relR, shor_guard_is_shAnt]
  intro j hj hg
  have hjN : j < N := by rw [valN_toN G.gNbare] at hj; exact hj
  rw [hbound j]
  exact hge j hjN hg

theorem vanillaShor_outcomes_row
    (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (m bits N aa ainv rec anc : Nat)
    (u : Nat → FormalRV.SQIRPort.BaseUCom (bits + anc))
    (G : ShorGrounding de F c m bits N aa ainv rec dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hass : shShorReq.assumes = some pre)
    (hout : shShorReq.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hN0 : 0 < N)
    (hmodmul : ModMulImpl aa N bits anc u)
    (hwt : ∀ i, i < m → uc_well_typed (u i))
    (hbound : ∀ j : Nat, (SExpr.evalF de F (c.withVar "r" ((j : Nat) : ℂ)) bound).re
      = 4 / (Real.pi ^ 2 * (invFact N : ℝ)))
    -- The one remaining gap — the composition.
    (hstate : ∀ j : Nat, j < N →
      (eventProb de F (c.withVar "r" ((j : Nat) : ℂ)) dim
        (c_eval C (Assertion.toVec de F (c.withVar "r" ((j : Nat) : ℂ)) dim pre
          * (Assertion.toVec de F (c.withVar "r" ((j : Nat) : ℂ)) dim pre)ᴴ)) pr).re
        = probability_of_success aa j N m bits anc u) :
    specOutcomesOf shShorReq de F c dim C :=
  vanillaShor_outcomes_row_of_bound de F c dim C m bits N aa ainv rec G pre pr bound _
    hass hout hbound
    (fun j hjN hg => by
      rw [hstate j hjN]
      exact Shor_correct_var_relaxed_invFact aa j N m bits anc u
        (shAnt_decode de F c m bits N aa ainv rec dim j G hN0 hg) hmodmul hwt)

#print axioms shAnt_decode
#print axioms ilog2_is_log2
#print axioms vanillaShor_outcomes_row_of_bound
#print axioms vanillaShor_outcomes_row

/-! ### the `outcomes` decode chain, gated

Left of each `=` is `SExpr.evalF` on the parsed body at the pinned `_lookup`; right of it is
SQIR's own shipped definition.  There is no ℕ transcription of the artifact anywhere in between,
so there is no twin that could drift away from the file. -/
#print axioms sh_outcomes_pin
#print axioms sh_cfDen_lookup
#print axioms sh_cfStep_lookup
#print axioms sh_modexpF_lookup
#print axioms sh_ofIter_lookup
#print axioms sh_ofPost_lookup
#print axioms sh_modexpF_value
#print axioms sh_cfDen_value
#print axioms sh_cfStep_value
#print axioms sh_ofIter_value
#print axioms sh_ofPost_value
#print axioms foldl_testBit_eq_mod
#print axioms bandRead_of_testBit
#print axioms rFound_decode
#print axioms rFound_is_r_found
#print axioms shor_blockCtx_recBase
#print axioms shorGrounding_at_blockCtx

end FormalRV.QParamSpec.CorpusShorRow.ReqDecode
