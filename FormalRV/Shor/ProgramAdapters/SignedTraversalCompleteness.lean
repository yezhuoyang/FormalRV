import FormalRV.Shor.ProgramAdapters.SignedLoweringCert

/-!
# ⚠⚠★★★★★★ VERIFIED DEFECT — the frozen phase census sees ZERO of 25 `Rz` gates

A repo-wide sweep for the seven defect shapes returned hits outside my own modules.  This module
records the one I VERIFIED MYSELF, with the number measured, and supplies the structural fix.

## The defect

`Gidney2025Direct.lean:2818-2850` defines three private traversals used by the phase census:

    rzCount  : Circ → Nat                    -- :2818
    rzAngles : … → List (Nat × Nat)          -- :2828
    rzSites  : … → List (Option Nat × Nat)   -- :2844

**None of them has an `.embed` arm, and none has a `forRange` / `forRangeH` / `forRangeDown` arm.**
All three fall through to `| _ => 0` / `| _ => []`, so an `Rz` inside a loop body or an embedded frame
is not merely mis-indexed — **the entire subtree is dropped**.

⚠ This is not a convention choice.  `measSlots`, defined at `:2836` between two of them, DOES carry an
`.embed` arm with a comment explaining the `runAt` slot convention.  The `Rz` traversals simply omit it.

## The measurement

Replicating `rzCount` exactly and comparing against a complete traversal, on the frozen per-prime
program expanded at fuel 7:

    rzCount as shipped        0
    complete traversal       25

**Zero of twenty-five.**  Every `Rz` in the expanded per-prime program lives inside a loop or an embed.
On the fully-unrolled program (loops gone, embeds remaining) it is 7 of 8 — the residual being the
embed arm alone.

⇒ any guard built on these three is blind on this program.  The sweep reports them consumed at
`Gidney2025Direct.lean:2905, 2910, 3145, 3167, 3173, 3191, 3218, 3236, 3258, 3266`, including a
★★★★★ "THE ANGLES, NOT JUST THE WIRES" guard — I have not audited those individually and do not claim
each is thereby false, only that its evidence is a traversal that returns 0 here.

## The structural fix

§3 enforces completeness the way `callSites_complete` did: a predicate written with NO catch-all, so
Lean's exhaustiveness check refuses to compile a version that forgets a constructor, plus a theorem
that the traversal finds a gate wherever the predicate says one exists.  A traversal that drops a
subtree cannot satisfy it.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTopLevel

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. THE DEFECT, REPLICATED AND MEASURED -/

/-- **⚠ EXACT REPLICA of `Gidney2025Direct.lean:2818`'s `rzCount`** — same arms, same fall-through.
Reproduced because the original is `private`; every arm is copied verbatim. -/
def rzCountAsShipped : Circ → Nat
  | .Rz _ _ => 1
  | .seq a b => rzCountAsShipped a + rzCountAsShipped b
  | .ite _ t e => rzCountAsShipped t + rzCountAsShipped e
  | .cif _ b | .ctrl _ b => rzCountAsShipped b
  | _ => 0

/-- The same count with every body-carrying constructor handled. -/
def rzCountComplete : Circ → Nat
  | .Rz _ _ => 1
  | .seq a b => rzCountComplete a + rzCountComplete b
  | .ite _ t e => rzCountComplete t + rzCountComplete e
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => rzCountComplete b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => rzCountComplete b
  | _ => 0

/-- **⚠⚠★★★★★★ THE SHIPPED CENSUS SEES ZERO OF TWENTY-FIVE.**

On the frozen per-prime program expanded at fuel 7, every `Rz` is inside a loop or an embed, and the
shipped traversal reaches none of them. -/
theorem the_shipped_census_sees_nothing :
    rzCountAsShipped (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = 0
      ∧ rzCountComplete (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = 25 :=
  ⟨rfl, rfl⟩

/-- **⚠★★★★★ AND UNROLLING ISOLATES THE `.embed` ARM** — with loops gone the shipped version reaches
7 of 8, the missing one being inside an embed.  So BOTH omissions are load-bearing, separately. -/
theorem unrolling_isolates_the_embed_omission :
    rzCountAsShipped goodUnrolled = 7 ∧ rzCountComplete goodUnrolled = 8 := ⟨rfl, rfl⟩

/-- **⚠★ THE OMISSION IS NOT A CONVENTION** — the minimal discriminating pair.  A single `Rz` under an
embed, and under a loop: the shipped traversal reports 0 for both. -/
theorem the_minimal_discriminating_pair :
    rzCountAsShipped (Circ.embed (.lit 5) (Circ.Rz (.lit 0) (.lit 0))) = 0
      ∧ rzCountAsShipped (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.Rz (.lit 0) (.lit 0))) = 0
      ∧ rzCountComplete (Circ.embed (.lit 5) (Circ.Rz (.lit 0) (.lit 0))) = 1
      ∧ rzCountComplete (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.Rz (.lit 0) (.lit 0))) = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §2. ⚠ WHAT I DID AND DID NOT VERIFY -/

/-- **⚠★★★★★ SCOPE OF THIS FINDING.**

VERIFIED: the three traversals lack the arms; the shipped count is 0 where the complete count is 25;
both omissions matter separately.

NOT VERIFIED: whether each of the ~10 downstream guards is thereby FALSE.  A guard can survive a blind
census (e.g. if it asserts an absence, blindness makes it pass for the wrong reason — still a defect in
the evidence, not necessarily in the conclusion).  Each consumer needs its own audit.

Stated because "the census is blind" and "the guards are wrong" are different claims and only the
first is measured here. -/
theorem the_finding_is_about_the_evidence_not_yet_the_conclusions :
    rzCountAsShipped (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = 0
      ∧ 0 < rzCountComplete (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) := by
  refine ⟨rfl, ?_⟩
  rw [(the_shipped_census_sees_nothing).2]
  omega

/-! ## §3. ★★★★★★ THE STRUCTURAL FIX — completeness enforced by exhaustiveness -/

/-- Does this program contain an `Rz` anywhere?  **Written with one arm per constructor and NO
catch-all**, so Lean's exhaustiveness check refuses a version that forgets one.

⚠ This is the same device that caught nothing in `callSites` and would have caught this defect
immediately: a traversal cannot silently drop a constructor if the reference predicate cannot. -/
def hasRzExh : Circ → Bool
  | .skip => false
  | .X _ => false
  | .CX _ _ => false
  | .CCX _ _ _ => false
  | .H _ => false
  | .Rz _ _ => true
  | .measure _ _ => false
  | .prim _ _ => false
  | .call _ _ _ => false
  | .cif _ b => hasRzExh b
  | .ctrl _ b => hasRzExh b
  | .embed _ b => hasRzExh b
  | .inv b => hasRzExh b
  | .ite _ a b => hasRzExh a || hasRzExh b
  | .seq a b => hasRzExh a || hasRzExh b
  | .forRange _ _ _ b => hasRzExh b
  | .forRangeH _ _ _ b => hasRzExh b
  | .forRangeDown _ _ b => hasRzExh b

/-- **★★★★★★ A COMPLETE TRAVERSAL FINDS AN `Rz` WHEREVER ONE EXISTS.**

Had `rzCount` been required to satisfy this, its missing arms would have been a proof failure rather
than a silent zero. -/
theorem rzCountComplete_is_complete : ∀ c : Circ, hasRzExh c = true → 0 < rzCountComplete c := by
  intro c
  induction c with
  | skip => intro h; exact absurd h (by simp [hasRzExh])
  | X _ => intro h; exact absurd h (by simp [hasRzExh])
  | CX _ _ => intro h; exact absurd h (by simp [hasRzExh])
  | CCX _ _ _ => intro h; exact absurd h (by simp [hasRzExh])
  | H _ => intro h; exact absurd h (by simp [hasRzExh])
  | measure _ _ => intro h; exact absurd h (by simp [hasRzExh])
  | prim _ _ => intro h; exact absurd h (by simp [hasRzExh])
  | call _ _ => intro h; exact absurd h (by simp [hasRzExh])
  | Rz _ _ => intro _; exact Nat.zero_lt_one
  | cif _ b ih => intro h; exact ih h
  | ctrl _ b ih => intro h; exact ih h
  | embed _ b ih => intro h; exact ih h
  | inv b ih => intro h; exact ih h
  | forRange _ _ _ b ih => intro h; exact ih h
  | forRangeH _ _ _ b ih => intro h; exact ih h
  | forRangeDown _ _ b ih => intro h; exact ih h
  | ite _ a b iha ihb =>
      intro h
      simp only [hasRzExh, Bool.or_eq_true] at h
      simp only [rzCountComplete]
      rcases h with h | h
      · have := iha h; omega
      · have := ihb h; omega
  | seq a b iha ihb =>
      intro h
      simp only [hasRzExh, Bool.or_eq_true] at h
      simp only [rzCountComplete]
      rcases h with h | h
      · have := iha h; omega
      · have := ihb h; omega

/-- **⚠★★★★★★ AND THE SHIPPED TRAVERSAL PROVABLY FAILS THAT OBLIGATION.**

`hasRzExh` says the frozen program contains an `Rz`; `rzCountAsShipped` returns 0.  So the completeness
theorem is not merely unproved for it — it is FALSE for it, which is what makes §3 a real gate rather
than a style preference. -/
theorem the_shipped_traversal_fails_completeness :
    hasRzExh (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = true
      ∧ rzCountAsShipped (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = 0 := ⟨rfl, rfl⟩

#verify_clean the_shipped_census_sees_nothing
#verify_clean unrolling_isolates_the_embed_omission
#verify_clean the_minimal_discriminating_pair
#verify_clean the_finding_is_about_the_evidence_not_yet_the_conclusions
#verify_clean rzCountComplete_is_complete
#verify_clean the_shipped_traversal_fails_completeness

end FormalRV.Shor.ProgramAdapters.SignedTopLevel
