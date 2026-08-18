/-
  FormalRV.Shor.ProgramAdapters.LibraryAnchor
  ───────────────────────────────────────────
  ★ Making the frozen GADGET LIBRARY load-bearing for the capstone.

  ## The gap this closes

  `shorProgram` contains `call "modMulMCP" [bits, N, …]`.  That call has TWO candidate meanings:

    (a) what the FROZEN GADGET LIBRARY says — `Circ.expand shorGadgets fuel (call "modMulMCP" …)`,
        which is what `AuditManifest.lean`'s two `#guard`s pin;
    (b) what the DENOTATION says — `DenoteU.denoteU` (DenoteU.lean:147) pattern-matches the
        *string* `"modMulMCP"` and substitutes `Equiv.cModMulMCP` directly.

  **`shorGadgets` is never consulted by (b).**  Grep: zero occurrences of `shorGadgets` in
  `DenoteU.lean` and `SpecTransplant.lean`; one docstring mention in `Denote.lean`.  So the
  capstone's arithmetic content does not depend on the library the manifest guards, and the
  manifest's library digest passing tells you nothing about the capstone.  The only bridge was
  two anonymous `example`s (Equiv.lean:841-844) — and both use `N = 3` and `N = 5`, i.e. ODD
  moduli, at which the pre-repair capstone's own hypotheses were unsatisfiable
  (`VanillaRelaxed.strict_hyps_exclude_odd`).  The anchor was checked only at parameters the
  theorem could not be applied to.

  ## What this module does about it

  1. **Names the obligation.**  §1 defines `LibraryFaithfulAt` (decidable, per-instance) and
     `LibraryFaithful` (the parametric statement).  The gap stops being a docstring and becomes
     a `Prop` with a name that can be cited, discharged, or listed as open.
  2. **Builds the library-side oracle family.**  §2 defines `libraryModMulFamily`, which reads
     the multiplier out of `shorGadgets` — not out of `cModMulMCP`.
  3. **Makes the library load-bearing, conditionally.**  §3 proves that GIVEN `LibraryFaithful`,
     the library-built family IS the denotation's family, so the success and factoring capstones
     hold for the family the manifest actually guards.  That is the theorem which converts the
     manifest's library digest from decoration into an audit control.
  4. **Widens the anchor.**  §4 discharges `LibraryFaithfulAt` at concrete instances, including
     ones at the parameters the repaired capstone is actually used at.

  ## Honest status

  `LibraryFaithful` is NOT proved parametrically here, and that is the one remaining
  mathematical gap in the vanilla arc.  It is a statement about `Circ.expand`'s fuel recursion at
  symbolic width, which needs per-gadget expansion lemmas — the `expand`-level analogue of what
  `Equiv.lean` already did at the `toGate` level.  Stating it as a single named obligation with
  discharged instances is strictly better than leaving it implicit in a matcher, and it is how
  the rest of this repo carries a known gap.
-/
import FormalRV.Shor.ProgramAdapters.VanillaFactoring

namespace FormalRV.Shor.ProgramAdapters

open FormalRV.SQIRPort FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gadgets
open FormalRV.Shor.ProgramAdapters.Equiv
open FormalRV.Shor.ProgramAdapters.SpecTransplant

/-! ## §1. The obligation, named -/

/-- **`LibraryFaithfulAt bits N a ainv`** — at these parameters, expanding the FROZEN GADGET
LIBRARY's `modMulMCP` call yields exactly the AST term the denotation substitutes.

Decidable, because `Circ` has `DecidableEq` and `Circ.expand` is computable — so every instance
is a `by decide`, and a drifted library body fails the build. -/
def LibraryFaithfulAt (bits N a ainv : Nat) : Prop :=
  Circ.expand shorGadgets 16
      (.call "modMulMCP" [.lit bits, .lit N, .lit a, .lit ainv] MapExpr.idM)
    = cModMulMCP bits N a ainv

instance (bits N a ainv : Nat) : Decidable (LibraryFaithfulAt bits N a ainv) := by
  unfold LibraryFaithfulAt; infer_instance

/-- **`LibraryFaithful`** — the parametric statement: the library and the denotation agree at
EVERY instantiation.  **This is the one open obligation in the vanilla arc.**  Everything in §3
is stated modulo it, explicitly, rather than assuming it silently. -/
def LibraryFaithful : Prop := ∀ bits N a ainv, LibraryFaithfulAt bits N a ainv

/-! ## §2. The oracle family read out of the LIBRARY

`SpecTransplant.astModMulFamily` builds its multiplier from `Equiv.cModMulMCP` — a hand-written
AST that the gadget library does not appear in.  This one builds it by expanding
`shorGadgets`, so the frozen library is on the path by construction. -/

/-- **The library-side oracle family.**  Iterate `i` is the frozen gadget library's own
`modMulMCP`, expanded, lowered by the language's `Circ.toGate`, then by `Gate.toUCom`.

Compare `SpecTransplant.astModMulFamily`: identical except that the multiplier comes from
`Circ.expand shorGadgets` rather than from `cModMulMCP`. -/
noncomputable def libraryModMulFamily (a ainv N bits : Nat) :
    Nat → BaseUCom (bits + sqir_modmult_rev_anc bits) :=
  fun i =>
    Gate.toUCom (bits + sqir_modmult_rev_anc bits)
      (Circ.toGate []
        (Circ.expand shorGadgets 16
          (.call "modMulMCP"
            [ .lit bits, .lit N
            , .lit ((a ^ (2 ^ i)) % N), .lit ((ainv ^ (2 ^ i)) % N) ] MapExpr.idM)))

/-! ## §3. The library becomes load-bearing -/

/-- **Given the anchor, the library family IS the denotation's family.**  This is the hop that
puts `shorGadgets` — and therefore `AuditManifest.lean`'s library digest — inside the capstone's
dependency path. -/
theorem libraryModMulFamily_eq (h : LibraryFaithful) (a ainv N bits : Nat) :
    libraryModMulFamily a ainv N bits = astModMulFamily a ainv N bits := by
  funext i
  unfold libraryModMulFamily astModMulFamily
  rw [h bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)]

/-- **The success bound holds for the LIBRARY-built family**, modulo the anchor. -/
theorem libraryShorProgram_correct_relaxed (h : LibraryFaithful)
    (a ainv r N m bits : Nat)
    (h_basic_r : BasicSettingRelaxed a r N m bits)
    (h_sizing : VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    probability_of_success a r N m bits (sqir_modmult_rev_anc bits)
        (libraryModMulFamily a ainv N bits)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [libraryModMulFamily_eq h]
  exact astShorProgram_correct_relaxed a ainv r N m bits h_basic_r h_sizing h_inv

/-- **The FACTORING capstone holds for the LIBRARY-built family**, modulo the anchor.  With
this, a drift in `shorGadgets` — which `AuditManifest`'s digest catches — is a drift in an
object the factoring claim genuinely depends on. -/
theorem libraryShorProgram_factors (h : LibraryFaithful)
    (a ainv r N m bits : Nat)
    (h_basic_r : BasicSettingRelaxed a r N m bits)
    (h_sizing : VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1)
    (hN : 1 < N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    FormalRV.NumberTheory.ShorFactoring.factoringSuccessProb a N m bits
        (sqir_modmult_rev_anc bits) (libraryModMulFamily a ainv N bits)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N := by
  rw [libraryModMulFamily_eq h]
  exact astShorProgram_factors a ainv r N m bits h_basic_r h_sizing h_inv hN hr_even hgood

/-! ## §4. Discharged instances of the anchor

Every one is `by decide`, so a change to any gadget body in `shorGadgets` fails the build here —
which is the property the manifest's name-level digest cannot provide. -/

/-- The anchor at `bits = 2`, `N = 3` (the instance `Equiv.lean:841` checks, restated as a NAMED
theorem rather than an anonymous `example`, so it can be cited). -/
theorem libraryFaithful_2_3 : LibraryFaithfulAt 2 3 2 2 := by decide

/-- The anchor at `bits = 3`, `N = 5`. -/
theorem libraryFaithful_3_5 : LibraryFaithfulAt 3 5 2 3 := by decide

/-- **The anchor at the parameters the repaired capstone is actually used at.**  The witness
configuration is `N = 15`, `bits = 5`; the pre-repair capstone could not reach it at all, so
this instance could not previously have been meaningful. -/
theorem libraryFaithful_at_witness15 : LibraryFaithfulAt 5 15 2 8 := by decide

/-- **Falsification test.**  The anchor is SENSITIVE, not a tautology: expanding the library at
one multiplier constant does NOT equal `cModMulMCP` at a different one.  A `decide` that always
succeeded would be indistinguishable from one that checks something; this is the check that it
checks something. -/
theorem libraryFaithful_is_sensitive :
    Circ.expand shorGadgets 16 (.call "modMulMCP" [.lit 2, .lit 3, .lit 2, .lit 2] MapExpr.idM)
      ≠ cModMulMCP 2 3 2 1 := by decide

/-- The library's gadget for the capstone's own witness parameters is not vacuous: expanding it
leaves no un-inlined call. -/
theorem libraryFaithful_witness15_noCall :
    (Circ.expand shorGadgets 16
      (.call "modMulMCP" [.lit 5, .lit 15, .lit 2, .lit 8] MapExpr.idM)).noCall = true := by decide

end FormalRV.Shor.ProgramAdapters

#verify_clean FormalRV.Shor.ProgramAdapters.libraryModMulFamily_eq
#verify_clean FormalRV.Shor.ProgramAdapters.libraryShorProgram_correct_relaxed
#verify_clean FormalRV.Shor.ProgramAdapters.libraryShorProgram_factors
#verify_clean FormalRV.Shor.ProgramAdapters.libraryFaithful_2_3
#verify_clean FormalRV.Shor.ProgramAdapters.libraryFaithful_3_5
#verify_clean FormalRV.Shor.ProgramAdapters.libraryFaithful_at_witness15
#verify_clean FormalRV.Shor.ProgramAdapters.libraryFaithful_is_sensitive
#verify_clean FormalRV.Shor.ProgramAdapters.libraryFaithful_witness15_noCall
